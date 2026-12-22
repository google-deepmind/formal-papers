module

public import PaperLib.Combinatorics.SetFamily.SkewBollobas.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.GeneralPositionMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Lovász's, Frankl's, and Tuza's Skew Bollobás Theorems

This module proves Lovász's (1977) skew Bollobás theorem for subspaces, Frankl's (1982) skew
set-pairs theorem, and Tuza's (1985) weighted skew set-pairs inequality, together with concrete
sharpness constructions:

1. **Lovász's Skew Bollobás Theorem for Subspaces**:
   - `Submodule.card_le_choose_add_of_isSkewBollobasSystem_of_infinite`: over an infinite field
     `F` and finite-dimensional space `V`, any `Fin m`-indexed skew Bollobás subspace system with
     `finrank F (A i) ≤ a` and `finrank F (B i) ≤ b` satisfies `m ≤ (a + b).choose a`, proved via
     direct-sum uniformization, general-position linear projection onto `Fin (a + b) → F`, and
     upper-triangular exterior-power pairing.
   - `Submodule.card_le_choose_add_of_isSkewBollobasSystem`: over an *arbitrary* field `F` and an
     *arbitrary* (possibly infinite-dimensional) `F`-vector space `V`, restricting to the finite
     ambient sum `⨆ i, (A i ⊔ B i)` and extending scalars along `algebraMap F (AlgebraicClosure F)`
     establishes `m ≤ (a + b).choose a` whenever each `A i` and `B i` is finite-dimensional, with
     `Fintype` and unordered `Submodule.IsBollobasSystem` (`Nat.card`) corollaries.
2. **Frankl's Skew Set-Pairs Theorem**:
   - `Finset.card_le_choose_add_of_isOrderedSkewBollobas`: for any ground type `α` (without
     finiteness or decidable equality on `α`), any `Fin m`-indexed ordered skew Bollobás set system
     with `#(A i) ≤ a` and `#(B i) ≤ b` satisfies `m ≤ (a + b).choose a`.
3. **Tuza's Weighted Skew Set-Pairs Inequality**:
   - `PaperLib.Finset.sum_pow_mul_one_sub_pow_le_one_of_isSkewCrossDisjointPairs` and
     `PaperLib.Finset.sum_pow_mul_one_sub_pow_le_one_of_isOrderedSkewBollobas`: for any finite
     skew cross-disjoint (or ordered skew Bollobás) set-pair system `(A, B)` and any `p ∈ [0, 1]`
     in a linearly ordered commutative ring `𝕜`, `∑ i, p ^ #(A i) * (1 - p) ^ #(B i) ≤ 1`.
4. **Sharpness constructions**:
   - Concrete extremal families attaining `m = (2 + 2).choose 2 = 6` on `Fin 4`
     (`Finset.exists_isOrderedSkewBollobas_card_eq_choose_fin_four`) and `Fin 4 → F`
     (`Submodule.exists_isSkewBollobasSystem_card_eq_choose_fin_four`).

## Main declarations

- `Submodule.card_le_choose_add_of_isSkewBollobasSystem_of_infinite`,
  `Submodule.card_le_choose_add_of_isSkewBollobasSystem`,
  `Submodule.fintypeCard_le_choose_add_of_isSkewBollobasSystem`,
  `Submodule.card_le_choose_add_of_isBollobasSystem`,
  `Submodule.finite_of_isBollobasSystem_of_finrank_le`,
  `Submodule.natCard_le_choose_add_of_isBollobasSystem`: Lovász's skew and symmetric Bollobás
  subspace theorems over arbitrary fields and vector spaces.
- `Finset.card_le_choose_add_of_isOrderedSkewBollobas`,
  `Finset.fintypeCard_le_choose_add_of_isOrderedSkewBollobas`: Frankl's skew set-pairs theorem.
- `PaperLib.Finset.sum_pow_mul_one_sub_pow_le_one_of_isSkewCrossDisjointPairs`,
  `PaperLib.Finset.sum_pow_mul_one_sub_pow_le_one_of_isOrderedSkewBollobas`: Tuza's weighted skew
  set-pairs inequality.
- `Finset.exists_isOrderedSkewBollobas_card_eq_choose_fin_four`,
  `Submodule.exists_isSkewBollobasSystem_card_eq_choose_fin_four`: sharpness witnesses for
  Frankl's and Lovász's theorems.

## References

* Erfei Yue, Benjian Lv, Péter Sziklai, Kaishun Wang, *A Bollob\'ass-type theorem on singular
  linear spaces*, arXiv:2408.05630 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Submodule

section LovaszHelpers

private lemma linearIndependent_finAppend_of_disjoint
    {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {a b : ℕ}
    {U U' : Submodule F W} (hdisj : Disjoint U U')
    {α : Fin a → W} {β : Fin b → W}
    (hα : LinearIndependent F α) (hβ : LinearIndependent F β)
    (hαU : ∀ k, α k ∈ U) (hβU' : ∀ k, β k ∈ U') :
    LinearIndependent F (Fin.append α β) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_add] at hc
  simp only [Fin.append_left, Fin.append_right] at hc
  have hsumA_mem : (∑ k : Fin a, c (Fin.castAdd b k) • α k) ∈ U :=
    U.sum_mem fun k _ ↦ U.smul_mem _ (hαU k)
  have hsumB_mem : (∑ k : Fin b, c (Fin.natAdd a k) • β k) ∈ U' :=
    U'.sum_mem fun k _ ↦ U'.smul_mem _ (hβU' k)
  have hsumA_eq_neg :
      (∑ k : Fin a, c (Fin.castAdd b k) • α k) = -(∑ k : Fin b, c (Fin.natAdd a k) • β k) :=
    eq_neg_of_add_eq_zero_left hc
  have hsumA_zero : ∑ k : Fin a, c (Fin.castAdd b k) • α k = 0 :=
    Submodule.disjoint_def.1 hdisj _ hsumA_mem (hsumA_eq_neg ▸ U'.neg_mem hsumB_mem)
  have hsumB_zero : ∑ k : Fin b, c (Fin.natAdd a k) • β k = 0 := by
    simpa [hsumA_zero] using hc
  have hcA := Fintype.linearIndependent_iff.1 hα (fun k ↦ c (Fin.castAdd b k)) hsumA_zero
  have hcB := Fintype.linearIndependent_iff.1 hβ (fun k ↦ c (Fin.natAdd a k)) hsumB_zero
  intro k
  exact Fin.addCases hcA hcB k

private lemma not_linearIndependent_finAppend_of_not_disjoint
    {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {a b : ℕ}
    {U U' : Submodule F W} [FiniteDimensional F U] [FiniteDimensional F U']
    (hU : Module.finrank F U = a) (hU' : Module.finrank F U' = b)
    (hnd : ¬ Disjoint U U') {α : Fin a → W} {β : Fin b → W}
    (hαU : ∀ k, α k ∈ U) (hβU' : ∀ k, β k ∈ U') :
    ¬ LinearIndependent F (Fin.append α β) := by
  intro hli
  have hmem : ∀ k : Fin (a + b), Fin.append α β k ∈ U ⊔ U' := by
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using Submodule.mem_sup_left (hαU i)
    · simpa using Submodule.mem_sup_right (hβU' j)
  let γ : Fin (a + b) → ↥(U ⊔ U') := fun k ↦ ⟨Fin.append α β k, hmem k⟩
  have hliγ : LinearIndependent F γ := hli.of_comp (U ⊔ U').subtype
  have hle : a + b ≤ Module.finrank F ↥(U ⊔ U') := by
    simpa using hliγ.fintype_card_le_finrank
  have : FiniteDimensional F ↥(U ⊓ U') :=
    FiniteDimensional.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  have hinf_pos : 0 < Module.finrank F ↥(U ⊓ U') :=
    Nat.pos_iff_ne_zero.2 fun h0 ↦ hnd (disjoint_iff.2 (Submodule.finrank_eq_zero.1 h0))
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U U'
  omega

private lemma card_le_choose_finrank_of_isSkewBollobasSystem_eq
    {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {m a b : ℕ} {A B : Fin m → Submodule F W}
    (h : IsSkewBollobasSystem A B)
    (hA : ∀ i, Module.finrank F (A i) = a) (hB : ∀ i, Module.finrank F (B i) = b) :
    m ≤ (Module.finrank F W).choose a := by
  let bA : ∀ i, Module.Basis (Fin a) F ↥(A i) :=
    fun i ↦ (Module.finBasis F ↥(A i)).reindex (finCongr (hA i))
  let bB : ∀ i, Module.Basis (Fin b) F ↥(B i) :=
    fun i ↦ (Module.finBasis F ↥(B i)).reindex (finCongr (hB i))
  let α : Fin m → Fin a → W := fun i k ↦ (bA i k : W)
  let β : Fin m → Fin b → W := fun i k ↦ (bB i k : W)
  let u : Fin m → ⋀[F]^a W := fun i ↦ exteriorPower.ιMulti F a (α i)
  let v : Fin m → ExteriorAlgebra F W := fun i ↦ ExteriorAlgebra.ιMulti F b (β i)
  have hmul_eq : ∀ i j,
      (u i : ExteriorAlgebra F W) * v j =
        (exteriorPower.ιMulti F (a + b) (Fin.append (α i) (β j)) : ExteriorAlgebra F W) := by
    intro i j
    rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_mul_ιMulti]
  refine exteriorPower.card_le_choose_of_coe_mul_ne_zero_of_lt_eq_zero (u := u) (v := v)
    (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · rw [hmul_eq, Ne, ZeroMemClass.coe_eq_zero, ← Ne, exteriorPower.ιMulti_ne_zero_iff]
    have hα_li : LinearIndependent F (α i) :=
      (bA i).linearIndependent.map' (A i).subtype (Submodule.ker_subtype _)
    have hβ_li : LinearIndependent F (β i) :=
      (bB i).linearIndependent.map' (B i).subtype (Submodule.ker_subtype _)
    exact linearIndependent_finAppend_of_disjoint (h.disjoint i) hα_li hβ_li
      (fun k ↦ (bA i k).property) (fun k ↦ (bB i k).property)
  · rw [hmul_eq, ZeroMemClass.coe_eq_zero]
    by_contra hne
    have hli := (exteriorPower.ιMulti_ne_zero_iff (Fin.append (α i) (β j))).1 hne
    exact not_linearIndependent_finAppend_of_not_disjoint (hA i) (hB j) (h.not_disjoint hij)
      (fun k ↦ (bA i k).property) (fun k ↦ (bB j k).property) hli

private lemma pad_skewBollobas_eq_of_le
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {m a b : ℕ} {A B : Fin m → Submodule F V}
    [∀ i, FiniteDimensional F (A i)] [∀ i, FiniteDimensional F (B i)]
    (h : IsSkewBollobasSystem A B)
    (hA : ∀ i, Module.finrank F (A i) ≤ a) (hB : ∀ i, Module.finrank F (B i) ≤ b) :
    ∃ (A' B' : Fin m → Submodule F (V × ((Fin m × Bool × Fin (a + b)) →₀ F))),
      IsSkewBollobasSystem A' B' ∧
        (∀ i, FiniteDimensional F (A' i) ∧ Module.finrank F (A' i) = a) ∧
        (∀ i, FiniteDimensional F (B' i) ∧ Module.finrank F (B' i) = b) := by
  let embA (i : Fin m) : {t // t ∈ Finset.range (a - Module.finrank F (A i))} ↪
      Fin m × Bool × Fin (a + b) :=
    ⟨fun t ↦ (i, false, ⟨t.val, by have := Finset.mem_range.1 t.property; omega⟩),
      fun t₁ t₂ ht ↦ Subtype.ext (by
        have h3 := congrArg (fun p : Fin m × Bool × Fin (a + b) ↦ (p.2.2 : ℕ)) ht
        exact h3)⟩
  let embB (i : Fin m) : {t // t ∈ Finset.range (b - Module.finrank F (B i))} ↪
      Fin m × Bool × Fin (a + b) :=
    ⟨fun t ↦ (i, true, ⟨t.val, by have := Finset.mem_range.1 t.property; omega⟩),
      fun t₁ t₂ ht ↦ Subtype.ext (by
        have h3 := congrArg (fun p : Fin m × Bool × Fin (a + b) ↦ (p.2.2 : ℕ)) ht
        exact h3)⟩
  let SA (i : Fin m) : Finset (Fin m × Bool × Fin (a + b)) :=
    (Finset.range (a - Module.finrank F (A i))).attach.map (embA i)
  let SB (i : Fin m) : Finset (Fin m × Bool × Fin (a + b)) :=
    (Finset.range (b - Module.finrank F (B i))).attach.map (embB i)
  let PA (i : Fin m) : Submodule F ((Fin m × Bool × Fin (a + b)) →₀ F) :=
    Finsupp.supported F F (SA i : Set _)
  let PB (i : Fin m) : Submodule F ((Fin m × Bool × Fin (a + b)) →₀ F) :=
    Finsupp.supported F F (SB i : Set _)
  let A' (i : Fin m) : Submodule F (V × ((Fin m × Bool × Fin (a + b)) →₀ F)) :=
    (A i).prod (PA i)
  let B' (i : Fin m) : Submodule F (V × ((Fin m × Bool × Fin (a + b)) →₀ F)) :=
    (B i).prod (PB i)
  have hdisj_S : ∀ i, Disjoint (SA i) (SB i) := by
    intro i
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rcases Finset.mem_map.1 hpA with ⟨t₁, _, rfl⟩
    rcases Finset.mem_map.1 hpB with ⟨t₂, _, hcontra⟩
    have hflag := congrArg (fun q : Fin m × Bool × Fin (a + b) ↦ q.2.1) hcontra
    exact Bool.false_ne_true hflag.symm
  have hskew' : IsSkewBollobasSystem A' B' := by
    refine isSkewBollobasSystem_iff.2 ⟨fun i ↦ ?_, fun i j hij hdisj ↦ h.not_disjoint hij ?_⟩
    · rw [Submodule.disjoint_def]
      rintro ⟨v, p⟩ ⟨hvA, hpA⟩ ⟨hvB, hpB⟩
      have hv0 : v = 0 := Submodule.disjoint_def.1 (h.disjoint i) v hvA hvB
      have hp0 : p = 0 := Submodule.disjoint_def.1
        (Finsupp.disjoint_supported_supported (Finset.disjoint_coe.2 (hdisj_S i))) p hpA hpB
      simp [hv0, hp0]
    · rw [Submodule.disjoint_def]
      intro v hvA hvB
      have h0 : ((v, 0) : V × ((Fin m × Bool × Fin (a + b)) →₀ F)) = 0 :=
        Submodule.disjoint_def.1 hdisj (v, 0) ⟨hvA, (PA i).zero_mem⟩ ⟨hvB, (PB j).zero_mem⟩
      exact congrArg Prod.fst h0
  refine ⟨A', B', hskew', fun i ↦ ?_, fun i ↦ ?_⟩
  · have : FiniteDimensional F (PA i) := Finsupp.finiteDimensional_supported_finset (SA i)
    have hfd : FiniteDimensional F (A' i) :=
      (Submodule.prodEquiv (A i) (PA i)).symm.finiteDimensional
    refine ⟨hfd, ?_⟩
    rw [(Submodule.prodEquiv (A i) (PA i)).finrank_eq, Module.finrank_prod,
      Finsupp.finrank_supported_finset, Finset.card_map, Finset.card_attach, Finset.card_range]
    have := hA i
    omega
  · have : FiniteDimensional F (PB i) := Finsupp.finiteDimensional_supported_finset (SB i)
    have hfd : FiniteDimensional F (B' i) :=
      (Submodule.prodEquiv (B i) (PB i)).symm.finiteDimensional
    refine ⟨hfd, ?_⟩
    rw [(Submodule.prodEquiv (B i) (PB i)).finrank_eq, Module.finrank_prod,
      Finsupp.finrank_supported_finset, Finset.card_map, Finset.card_attach, Finset.card_range]
    have := hB i
    omega

private lemma linearIndependent_map_ringHom
    {F K : Type*} [Field F] [Field K] (σ : F →+* K) {d N : ℕ}
    {v : Fin d → Fin N → F} (hv : LinearIndependent F v) :
    LinearIndependent K (fun j k ↦ σ (v j k)) := by
  have hneF : exteriorPower.ιMulti F d v ≠ 0 := (exteriorPower.ιMulti_ne_zero_iff v).2 hv
  let bF := (Pi.basisFun F (Fin N)).exteriorPower d
  let bK := (Pi.basisFun K (Fin N)).exteriorPower d
  have hreprF : bF.repr (exteriorPower.ιMulti F d v) ≠ 0 :=
    fun h0 ↦ hneF (bF.repr.injective (by simpa using h0))
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hreprF
  rw [zero_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti] at hs
  simp only [Module.Basis.coord_apply, Pi.basisFun_repr] at hs
  have hsK : bK.repr (exteriorPower.ιMulti K d (fun j k ↦ σ (v j k))) s ≠ 0 := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
    simp only [Module.Basis.coord_apply, Pi.basisFun_repr]
    have hmat :
        (Matrix.of fun i j : Fin d ↦ σ (v i (Set.powersetCard.ofFinEmbEquiv.symm s j))) =
          σ.mapMatrix (Matrix.of fun i j : Fin d ↦
            v i (Set.powersetCard.ofFinEmbEquiv.symm s j)) := by
      ext i j
      simp
    rw [hmat, ← σ.map_det]
    exact (map_ne_zero σ).2 hs
  have hneK : exteriorPower.ιMulti K d (fun j k ↦ σ (v j k)) ≠ 0 :=
    fun h0 ↦ hsK (by simp [h0])
  exact (exteriorPower.ιMulti_ne_zero_iff _).1 hneK

private lemma disjoint_span_of_linearIndependent_append
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {a b : ℕ}
    {α : Fin a → W} {β : Fin b → W} (hli : LinearIndependent K (Fin.append α β)) :
    Disjoint (Submodule.span K (Set.range α)) (Submodule.span K (Set.range β)) := by
  have hα : LinearIndependent K α := by
    simpa [Function.comp_def] using hli.comp (Fin.castAdd b) (Fin.castAdd_injective a b)
  have hβ : LinearIndependent K β := by
    simpa [Function.comp_def] using hli.comp (Fin.natAdd a) (Fin.natAdd_injective b a)
  let bα := Module.Basis.span hα
  let bβ := Module.Basis.span hβ
  rw [Submodule.disjoint_def]
  intro x hxA hxB
  let xA : ↥(Submodule.span K (Set.range α)) := ⟨x, hxA⟩
  let xB : ↥(Submodule.span K (Set.range β)) := ⟨x, hxB⟩
  have hsumA : x = ∑ r : Fin a, bα.repr xA r • α r := by
    simpa [bα] using congrArg Subtype.val (bα.sum_repr xA).symm
  have hsumB : x = ∑ s : Fin b, bβ.repr xB s • β s := by
    simpa [bβ] using congrArg Subtype.val (bβ.sum_repr xB).symm
  let c : Fin (a + b) → K := Fin.addCases (fun r ↦ bα.repr xA r) (fun s ↦ -bβ.repr xB s)
  have hc0 : ∑ t : Fin (a + b), c t • Fin.append α β t = 0 := by
    rw [Fin.sum_univ_add]
    simp only [c, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
      neg_smul, Finset.sum_neg_distrib, ← hsumA, ← hsumB, add_neg_cancel]
  have hc_all := Fintype.linearIndependent_iff.1 hli c hc0
  have hcA : ∀ r : Fin a, bα.repr xA r = 0 := by
    intro r
    simpa [c] using hc_all (Fin.castAdd b r)
  rw [hsumA]
  exact Finset.sum_eq_zero fun r _ ↦ by simp [hcA r]

private lemma exists_skewBollobas_map_ringHom
    {F K : Type*} [Field F] [Field K] (σ : F →+* K) {m a b N : ℕ}
    {A B : Fin m → Submodule F (Fin N → F)}
    (h : IsSkewBollobasSystem A B)
    (hA : ∀ i, Module.finrank F (A i) = a) (hB : ∀ i, Module.finrank F (B i) = b) :
    ∃ AK BK : Fin m → Submodule K (Fin N → K),
      IsSkewBollobasSystem AK BK ∧
        (∀ i, Module.finrank K (AK i) ≤ a) ∧ ∀ i, Module.finrank K (BK i) ≤ b := by
  let bA : ∀ i, Module.Basis (Fin a) F ↥(A i) :=
    fun i ↦ (Module.finBasis F ↥(A i)).reindex (finCongr (hA i))
  let bB : ∀ i, Module.Basis (Fin b) F ↥(B i) :=
    fun i ↦ (Module.finBasis F ↥(B i)).reindex (finCongr (hB i))
  let αF : Fin m → Fin a → Fin N → F := fun i r ↦ (bA i r : Fin N → F)
  let βF : Fin m → Fin b → Fin N → F := fun i r ↦ (bB i r : Fin N → F)
  let αK : Fin m → Fin a → Fin N → K := fun i r k ↦ σ (αF i r k)
  let βK : Fin m → Fin b → Fin N → K := fun i r k ↦ σ (βF i r k)
  let AK : Fin m → Submodule K (Fin N → K) := fun i ↦ Submodule.span K (Set.range (αK i))
  let BK : Fin m → Submodule K (Fin N → K) := fun i ↦ Submodule.span K (Set.range (βK i))
  have hαF_li : ∀ i, LinearIndependent F (αF i) :=
    fun i ↦ (bA i).linearIndependent.map' (A i).subtype (Submodule.ker_subtype _)
  have hβF_li : ∀ i, LinearIndependent F (βF i) :=
    fun i ↦ (bB i).linearIndependent.map' (B i).subtype (Submodule.ker_subtype _)
  refine ⟨AK, BK, isSkewBollobasSystem_iff.2 ⟨fun i ↦ ?_, fun i j hij hdisjK ↦ ?_⟩,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · have hcatF : LinearIndependent F (Fin.append (αF i) (βF i)) :=
      linearIndependent_finAppend_of_disjoint (h.disjoint i) (hαF_li i) (hβF_li i)
        (fun r ↦ (bA i r).property) (fun r ↦ (bB i r).property)
    have hcat_eq : (fun t k ↦ σ (Fin.append (αF i) (βF i) t k)) = Fin.append (αK i) (βK i) := by
      ext t k
      exact Fin.addCases (fun _ ↦ by simp [αK]) (fun _ ↦ by simp [βK]) t
    exact disjoint_span_of_linearIndependent_append
      (hcat_eq ▸ linearIndependent_map_ringHom σ hcatF)
  · have hndF := h.not_disjoint hij
    rw [disjoint_iff] at hndF
    obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hndF
    let xA : ↥(A i) := ⟨x, hxmem.1⟩
    let xB : ↥(B j) := ⟨x, hxmem.2⟩
    let xK : Fin N → K := fun k ↦ σ (x k)
    have hxK_ne : xK ≠ 0 := fun h0 ↦ hx0 <| by
      ext k
      exact σ.injective (by simpa [xK] using congr_fun h0 k)
    have hxK_A : xK ∈ AK i := by
      have hsumA : (xA : Fin N → F) = ∑ r : Fin a, (bA i).repr xA r • αF i r := by
        have hrepr := congrArg (A i).subtype ((bA i).sum_repr xA).symm
        rw [map_sum] at hrepr
        exact hrepr
      have hxK_eq : xK = ∑ r : Fin a, σ ((bA i).repr xA r) • αK i r := by
        ext k
        have hk := congr_fun hsumA k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        simpa [xK, αK, map_sum, map_mul] using congrArg σ hk
      rw [hxK_eq]
      exact (AK i).sum_mem fun r _ ↦ (AK i).smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
    have hxK_B : xK ∈ BK j := by
      have hsumB : (xB : Fin N → F) = ∑ r : Fin b, (bB j).repr xB r • βF j r := by
        have hrepr := congrArg (B j).subtype ((bB j).sum_repr xB).symm
        rw [map_sum] at hrepr
        exact hrepr
      have hxK_eq : xK = ∑ r : Fin b, σ ((bB j).repr xB r) • βK j r := by
        ext k
        have hk := congr_fun hsumB k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        simpa [xK, βK, map_sum, map_mul] using congrArg σ hk
      rw [hxK_eq]
      exact (BK j).sum_mem fun r _ ↦ (BK j).smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
    exact hxK_ne (Submodule.disjoint_def.1 hdisjK xK hxK_A hxK_B)
  · rw [finrank_span_eq_card (linearIndependent_map_ringHom σ (hαF_li i)), Fintype.card_fin]
  · rw [finrank_span_eq_card (linearIndependent_map_ringHom σ (hβF_li i)), Fintype.card_fin]

end LovaszHelpers

section LovaszTheorem

/-- **Lovász's Skew Bollobás Theorem for Subspaces (infinite-field finite-dimensional form)**:
over an infinite field `F` and a finite-dimensional `F`-vector space `V`, any `Fin m`-indexed skew
Bollobás subspace system `(A, B)` with `Module.finrank F (A i) ≤ a` and
`Module.finrank F (B i) ≤ b` satisfies `m ≤ (a + b).choose a`. -/
theorem card_le_choose_add_of_isSkewBollobasSystem_of_infinite
    {F V : Type*} [Field F] [Infinite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {m a b : ℕ} {A B : Fin m → Submodule F V}
    (h : IsSkewBollobasSystem A B)
    (hA : ∀ i, Module.finrank F (A i) ≤ a) (hB : ∀ i, Module.finrank F (B i) ≤ b) :
    m ≤ (a + b).choose a := by
  obtain ⟨A', B', hskew', hA', hB'⟩ := pad_skewBollobas_eq_of_le h hA hB
  let V' := V × ((Fin m × Bool × Fin (a + b)) →₀ F)
  let U : (Fin m ⊕ Fin m ⊕ (Fin m × Fin m)) → Submodule F V' := fun idx ↦
    match idx with
    | Sum.inl i => A' i
    | Sum.inr (Sum.inl i) => B' i
    | Sum.inr (Sum.inr p) => A' p.1 ⊔ B' p.2
  obtain ⟨φ, hφ⟩ := LinearMap.exists_inGeneralPosition_of_infinite (W := Fin (a + b) → F) U
  have hW : Module.finrank F (Fin (a + b) → F) = a + b := Module.finrank_fin_fun F
  have hdimA : ∀ i, Module.finrank F ((A' i).map φ) = a := by
    intro i
    have hi := hφ.apply_finrank (Sum.inl i)
    dsimp [U] at hi
    rw [hi, (hA' i).2, hW, Nat.min_eq_left (Nat.le_add_right a b)]
  have hdimB : ∀ i, Module.finrank F ((B' i).map φ) = b := by
    intro i
    have hi := hφ.apply_finrank (Sum.inr (Sum.inl i))
    dsimp [U] at hi
    rw [hi, (hB' i).2, hW, Nat.min_eq_left (Nat.le_add_left b a)]
  have hdimInf : ∀ i j,
      Module.finrank F ↥((A' i).map φ ⊓ (B' j).map φ) = Module.finrank F ↥(A' i ⊓ B' j) := by
    intro i j
    have hsup_le : Module.finrank F ↥(A' i ⊔ B' j) ≤ a + b := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A' i) (B' j)
      rw [(hA' i).2, (hB' j).2] at h1
      omega
    have hij := hφ.apply_finrank (Sum.inr (Sum.inr (i, j)))
    dsimp [U] at hij
    rw [hW, Nat.min_eq_left hsup_le, Submodule.map_sup] at hij
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq ((A' i).map φ) ((B' j).map φ)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (A' i) (B' j)
    rw [hdimA i, hdimB j, hij] at h1
    rw [(hA' i).2, (hB' j).2] at h2
    omega
  have hskew_map : IsSkewBollobasSystem (fun i ↦ (A' i).map φ) (fun i ↦ (B' i).map φ) := by
    rw [isSkewBollobasSystem_iff_finrank]
    have hskew_orig := (isSkewBollobasSystem_iff_finrank (A := A') (B := B')).1 hskew'
    exact ⟨fun i ↦ by rw [hdimInf i i, hskew_orig.1 i],
      fun i j hij ↦ by rw [hdimInf i j]; exact hskew_orig.2 hij⟩
  have hbound := card_le_choose_finrank_of_isSkewBollobasSystem_eq hskew_map hdimA hdimB
  rwa [hW] at hbound

/-- **Lovász's Skew Bollobás Theorem for Subspaces**: over *any* field `F` and *any* `F`-vector
space `V`, if `(A, B)` is a `Fin m`-indexed skew Bollobás system of finite-dimensional subspaces
with `Module.finrank F (A i) ≤ a` and `Module.finrank F (B i) ≤ b`, then `m ≤ (a + b).choose a`. -/
theorem card_le_choose_add_of_isSkewBollobasSystem
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {m a b : ℕ} {A B : Fin m → Submodule F V}
    [∀ i, FiniteDimensional F (A i)] [∀ i, FiniteDimensional F (B i)]
    (h : IsSkewBollobasSystem A B)
    (hA : ∀ i, Module.finrank F (A i) ≤ a) (hB : ∀ i, Module.finrank F (B i) ≤ b) :
    m ≤ (a + b).choose a := by
  obtain ⟨A', B', hskew', hA', hB'⟩ := pad_skewBollobas_eq_of_le h hA hB
  have : ∀ i, FiniteDimensional F (A' i) := fun i ↦ (hA' i).1
  have : ∀ i, FiniteDimensional F (B' i) := fun i ↦ (hB' i).1
  let U : Submodule F (V × ((Fin m × Bool × Fin (a + b)) →₀ F)) := ⨆ i : Fin m, (A' i ⊔ B' i)
  have hAU : ∀ i, A' i ≤ U := fun i ↦ le_sup_left.trans (le_iSup (fun j ↦ A' j ⊔ B' j) i)
  have hBU : ∀ i, B' i ≤ U := fun i ↦ le_sup_right.trans (le_iSup (fun j ↦ A' j ⊔ B' j) i)
  let N := Module.finrank F U
  let eU : U ≃ₗ[F] (Fin N → F) := (Module.finBasis F U).equivFun
  let A₁ : Fin m → Submodule F (Fin N → F) := fun i ↦ ((A' i).comap U.subtype).map eU.toLinearMap
  let B₁ : Fin m → Submodule F (Fin N → F) := fun i ↦ ((B' i).comap U.subtype).map eU.toLinearMap
  have hmapA₁ : ∀ i, ((A' i).comap U.subtype).map U.subtype = A' i :=
    fun i ↦ Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact hAU i)
  have hmapB₁ : ∀ i, ((B' i).comap U.subtype).map U.subtype = B' i :=
    fun i ↦ Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact hBU i)
  have hdimA₁ : ∀ i, Module.finrank F (A₁ i) = a := by
    intro i
    rw [LinearEquiv.finrank_map_eq, ← Submodule.finrank_map_subtype_eq, hmapA₁ i, (hA' i).2]
  have hdimB₁ : ∀ i, Module.finrank F (B₁ i) = b := by
    intro i
    rw [LinearEquiv.finrank_map_eq, ← Submodule.finrank_map_subtype_eq, hmapB₁ i, (hB' i).2]
  have hskew₁ : IsSkewBollobasSystem A₁ B₁ := by
    rw [isSkewBollobasSystem_map_iff_of_injective eU.injective,
      ← isSkewBollobasSystem_map_iff_of_injective U.injective_subtype]
    simpa [hmapA₁, hmapB₁] using hskew'
  obtain ⟨AK, BK, hskewK, hdimAK, hdimBK⟩ :=
    exists_skewBollobas_map_ringHom (algebraMap F (AlgebraicClosure F)) hskew₁ hdimA₁ hdimB₁
  exact card_le_choose_add_of_isSkewBollobasSystem_of_infinite hskewK hdimAK hdimBK

/-- `Fintype` and `LinearOrder` version of `Submodule.card_le_choose_add_of_isSkewBollobasSystem`:
any skew Bollobás system of finite-dimensional subspaces indexed by a finite linearly ordered type
`ι` with `Module.finrank F (A i) ≤ a` and `Module.finrank F (B i) ≤ b` satisfies
`Fintype.card ι ≤ (a + b).choose a`. -/
theorem fintypeCard_le_choose_add_of_isSkewBollobasSystem
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι] [LinearOrder ι]
    {a b : ℕ} {A B : ι → Submodule F V}
    [∀ i, FiniteDimensional F (A i)] [∀ i, FiniteDimensional F (B i)]
    (h : IsSkewBollobasSystem A B)
    (hA : ∀ i, Module.finrank F (A i) ≤ a) (hB : ∀ i, Module.finrank F (B i) ≤ b) :
    Fintype.card ι ≤ (a + b).choose a := by
  let e : Fin (Fintype.card ι) ≃o ↥(Finset.univ : Finset ι) :=
    (Finset.univ : Finset ι).orderIsoOfFin (Finset.card_univ)
  let g : Fin (Fintype.card ι) → ι := fun k ↦ (e k).val
  have hg : StrictMono g := fun _ _ hlt ↦ Subtype.mk_lt_mk.1 (e.strictMono hlt)
  have : ∀ k, FiniteDimensional F ((A ∘ g) k) :=
    fun k ↦ inferInstanceAs (FiniteDimensional F (A (g k)))
  have : ∀ k, FiniteDimensional F ((B ∘ g) k) :=
    fun k ↦ inferInstanceAs (FiniteDimensional F (B (g k)))
  exact card_le_choose_add_of_isSkewBollobasSystem (h.comp_strictMono hg)
    (fun k ↦ hA (g k)) (fun k ↦ hB (g k))

/-- **Lovász's Bollobás Theorem for Subspaces (`Fin m` form)**: over any field `F` and any
`F`-vector space `V`, any `Fin m`-indexed Bollobás system `(A, B)` of finite-dimensional subspaces
with `Module.finrank F (A i) ≤ a` and `Module.finrank F (B i) ≤ b` satisfies
`m ≤ (a + b).choose a`. -/
theorem card_le_choose_add_of_isBollobasSystem
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {m a b : ℕ} {A B : Fin m → Submodule F V}
    [∀ i, FiniteDimensional F (A i)] [∀ i, FiniteDimensional F (B i)]
    (h : IsBollobasSystem A B)
    (hA : ∀ i, Module.finrank F (A i) ≤ a) (hB : ∀ i, Module.finrank F (B i) ≤ b) :
    m ≤ (a + b).choose a :=
  card_le_choose_add_of_isSkewBollobasSystem h.isSkewBollobasSystem hA hB

/-- Any index type `ι` carrying a Bollobás system `(A, B)` of finite-dimensional subspaces with
uniform dimension bounds `Module.finrank F (A i) ≤ a` and `Module.finrank F (B i) ≤ b` is
automatically `Finite`. -/
theorem finite_of_isBollobasSystem_of_finrank_le
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    {a b : ℕ} {A B : ι → Submodule F V}
    [∀ i, FiniteDimensional F (A i)] [∀ i, FiniteDimensional F (B i)]
    (h : IsBollobasSystem A B)
    (hA : ∀ i, Module.finrank F (A i) ≤ a) (hB : ∀ i, Module.finrank F (B i) ≤ b) :
    Finite ι := by
  by_contra hinf
  have : Infinite ι := not_finite_iff_infinite.1 hinf
  let e : Fin ((a + b).choose a + 1) ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  have : ∀ k, FiniteDimensional F ((A ∘ e) k) :=
    fun k ↦ inferInstanceAs (FiniteDimensional F (A (e k)))
  have : ∀ k, FiniteDimensional F ((B ∘ e) k) :=
    fun k ↦ inferInstanceAs (FiniteDimensional F (B (e k)))
  have hcard := card_le_choose_add_of_isBollobasSystem
    (h.comp_injective e.injective) (fun k ↦ hA (e k)) (fun k ↦ hB (e k))
  omega

/-- **Lovász's Bollobás Theorem for Subspaces (`Nat.card` form)**: without assuming `[Finite ι]` or
any order on `ι`, any Bollobás system `(A, B)` of finite-dimensional subspaces with
`Module.finrank F (A i) ≤ a` and `Module.finrank F (B i) ≤ b` satisfies
`Nat.card ι ≤ (a + b).choose a`. -/
theorem natCard_le_choose_add_of_isBollobasSystem
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    {a b : ℕ} {A B : ι → Submodule F V}
    [∀ i, FiniteDimensional F (A i)] [∀ i, FiniteDimensional F (B i)]
    (h : IsBollobasSystem A B)
    (hA : ∀ i, Module.finrank F (A i) ≤ a) (hB : ∀ i, Module.finrank F (B i) ≤ b) :
    Nat.card ι ≤ (a + b).choose a := by
  have : Finite ι := finite_of_isBollobasSystem_of_finrank_le h hA hB
  cases nonempty_fintype ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have : ∀ k, FiniteDimensional F ((A ∘ e) k) :=
    fun k ↦ inferInstanceAs (FiniteDimensional F (A (e k)))
  have : ∀ k, FiniteDimensional F ((B ∘ e) k) :=
    fun k ↦ inferInstanceAs (FiniteDimensional F (B (e k)))
  rw [Nat.card_eq_fintype_card]
  exact card_le_choose_add_of_isBollobasSystem
    (h.comp_injective e.injective) (fun k ↦ hA (e k)) (fun k ↦ hB (e k))

end LovaszTheorem

end Submodule

namespace Finset

section FranklTheorem

/-- **Frankl's Skew Set-Pairs Theorem**: for any ground type `α` (without finiteness or decidable
equality on `α`), any `Fin m`-indexed ordered skew Bollobás family `(A, B)` of finite subsets of
`α` with `#(A i) ≤ a` and `#(B i) ≤ b` satisfies `m ≤ (a + b).choose a`. -/
theorem card_le_choose_add_of_isOrderedSkewBollobas
    {α : Type*} {m a b : ℕ} {A B : Fin m → Finset α}
    (h : IsOrderedSkewBollobas A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b) :
    m ≤ (a + b).choose a := by
  obtain ⟨A', B', hskew', hA', hB'⟩ := h.exists_card_eq_of_le hA hB
  let Asub : Fin m → Submodule ℚ ((α ⊕ (Fin m × Bool × ℕ)) →₀ ℚ) :=
    fun i ↦ Finsupp.supported ℚ ℚ (A' i : Set _)
  let Bsub : Fin m → Submodule ℚ ((α ⊕ (Fin m × Bool × ℕ)) →₀ ℚ) :=
    fun i ↦ Finsupp.supported ℚ ℚ (B' i : Set _)
  have : ∀ i, FiniteDimensional ℚ (Asub i) := fun i ↦ Finsupp.finiteDimensional_supported_finset _
  have : ∀ i, FiniteDimensional ℚ (Bsub i) := fun i ↦ Finsupp.finiteDimensional_supported_finset _
  have hskew_sub : Submodule.IsSkewBollobasSystem Asub Bsub :=
    Finsupp.isSkewBollobasSystem_supported_iff.2 hskew'
  refine Submodule.card_le_choose_add_of_isSkewBollobasSystem hskew_sub
    (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [Finsupp.finrank_supported_finset, hA' i]
  · rw [Finsupp.finrank_supported_finset, hB' i]

/-- `Fintype` and `LinearOrder` version of `Finset.card_le_choose_add_of_isOrderedSkewBollobas`:
any ordered skew Bollobás family indexed by a finite linearly ordered type `ι` with `#(A i) ≤ a`
and `#(B i) ≤ b` satisfies `Fintype.card ι ≤ (a + b).choose a`. -/
theorem fintypeCard_le_choose_add_of_isOrderedSkewBollobas
    {α ι : Type*} [Fintype ι] [LinearOrder ι] {a b : ℕ} {A B : ι → Finset α}
    (h : IsOrderedSkewBollobas A B) (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b) :
    Fintype.card ι ≤ (a + b).choose a := by
  let e : Fin (Fintype.card ι) ≃o ↥(Finset.univ : Finset ι) :=
    (Finset.univ : Finset ι).orderIsoOfFin (Finset.card_univ)
  let g : Fin (Fintype.card ι) → ι := fun k ↦ (e k).val
  have hg : StrictMono g := fun _ _ hlt ↦ Subtype.mk_lt_mk.1 (e.strictMono hlt)
  exact card_le_choose_add_of_isOrderedSkewBollobas (h.comp_strictMono hg)
    (fun k ↦ hA (g k)) (fun k ↦ hB (g k))

end FranklTheorem

end Finset

namespace PaperLib.Finset

section TuzaInequality

/-- Helper identity: summing `p ^ #S * (1 - p) ^ #(U \ S)` over all subsets `S ⊆ U` equals `1`. -/
private lemma sum_powerset_binomial_weight {α 𝕜 : Type*} [DecidableEq α] [CommRing 𝕜]
    (U : _root_.Finset α) (p : 𝕜) :
    ∑ S ∈ U.powerset, p ^ #S * (1 - p) ^ #(U \ S) = 1 := by
  induction U using _root_.Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [_root_.Finset.powerset_insert, _root_.Finset.sum_union]
    · have h1 : ∑ S ∈ U.powerset, p ^ #S * (1 - p) ^ #(insert a U \ S) =
          (1 - p) * ∑ S ∈ U.powerset, p ^ #S * (1 - p) ^ #(U \ S) := by
        rw [_root_.Finset.mul_sum]
        refine _root_.Finset.sum_congr rfl fun S hS ↦ ?_
        have haS : a ∉ S := fun h ↦ ha (_root_.Finset.mem_powerset.mp hS h)
        have haUS : a ∉ U \ S := fun h ↦ ha (_root_.Finset.mem_sdiff.mp h).1
        rw [_root_.Finset.insert_sdiff_of_notMem U haS, _root_.Finset.card_insert_of_notMem haUS,
          pow_succ]
        ring
      have h2 : ∑ S ∈ U.powerset.image (insert a), p ^ #S * (1 - p) ^ #(insert a U \ S) =
          p * ∑ S ∈ U.powerset, p ^ #S * (1 - p) ^ #(U \ S) := by
        rw [_root_.Finset.sum_image]
        · rw [_root_.Finset.mul_sum]
          refine _root_.Finset.sum_congr rfl fun S hS ↦ ?_
          have haS : a ∉ S := fun h ↦ ha (_root_.Finset.mem_powerset.mp hS h)
          have hsd : insert a U \ insert a S = U \ S := by
            ext x
            simp only [_root_.Finset.mem_sdiff, _root_.Finset.mem_insert, not_or]
            exact ⟨fun ⟨hx, hne, hS⟩ ↦ ⟨hx.resolve_left hne, hS⟩,
              fun ⟨hU, hS⟩ ↦ ⟨Or.inr hU, fun h ↦ ha (h ▸ hU), hS⟩⟩
          rw [_root_.Finset.card_insert_of_notMem haS, hsd, pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ hEq
          have ha1 : a ∉ S₁ := fun h ↦ ha (_root_.Finset.mem_powerset.mp hS₁ h)
          have ha2 : a ∉ S₂ := fun h ↦ ha (_root_.Finset.mem_powerset.mp hS₂ h)
          rw [← _root_.Finset.erase_insert ha1, ← _root_.Finset.erase_insert ha2, hEq]
      rw [h1, h2, ih]
      ring
    · rw [_root_.Finset.disjoint_left]
      intro S hS hSim
      obtain ⟨T, _, rfl⟩ := _root_.Finset.mem_image.mp hSim
      exact ha (_root_.Finset.mem_powerset.mp hS (_root_.Finset.mem_insert_self a T))

/-- **Tuza's Weighted Skew Set-Pairs Inequality**: for any finite index type `ι`, any (possibly
infinite) ground type `α` (without decidable equality), any skew cross-disjoint set-pair family
`(A, B)` (`Disjoint (A i) (B i)` and for distinct `i ≠ j` at least one of `(A i, B j)` or
`(A j, B i)` is not disjoint), and any `p ∈ [0, 1]` in a linearly ordered commutative ring `𝕜`,
`∑ i : ι, p ^ #(A i) * (1 - p) ^ #(B i) ≤ 1`. -/
theorem sum_pow_mul_one_sub_pow_le_one_of_isSkewCrossDisjointPairs
    {α ι 𝕜 : Type*} [Fintype ι]
    [CommRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {A B : ι → _root_.Finset α} (h : _root_.Finset.IsSkewCrossDisjointPairs A B)
    {p : 𝕜} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i : ι, p ^ #(A i) * (1 - p) ^ #(B i) ≤ 1 := by
  classical
  let U : _root_.Finset α := _root_.Finset.univ.biUnion fun i ↦ A i ∪ B i
  let w : _root_.Finset α → 𝕜 := fun S ↦ p ^ #S * (1 - p) ^ #(U \ S)
  let E : ι → _root_.Finset (_root_.Finset α) := fun i ↦
    U.powerset.filter fun S ↦ A i ⊆ S ∧ Disjoint (B i) S
  have hE_disj : ((_root_.Finset.univ : _root_.Finset ι) : Set ι).PairwiseDisjoint E := by
    intro i _ j _ hij
    rw [Function.onFun, _root_.Finset.disjoint_left]
    intro S hSi hSj
    rw [_root_.Finset.mem_filter] at hSi hSj
    rcases h.not_disjoint_or hij with hnd | hnd
    · obtain ⟨x, hxA, hxB⟩ := _root_.Finset.not_disjoint_iff.mp hnd
      exact _root_.Finset.disjoint_left.mp hSj.2.2 hxB (hSi.2.1 hxA)
    · obtain ⟨x, hxA, hxB⟩ := _root_.Finset.not_disjoint_iff.mp hnd
      exact _root_.Finset.disjoint_left.mp hSi.2.2 hxB (hSj.2.1 hxA)
  have hE_sum : ∀ i : ι, ∑ S ∈ E i, w S = p ^ #(A i) * (1 - p) ^ #(B i) := by
    intro i
    let V : _root_.Finset α := U \ (A i ∪ B i)
    have hAsub : A i ⊆ U := fun x hx ↦
      _root_.Finset.mem_biUnion.mpr ⟨i, _root_.Finset.mem_univ i,
        _root_.Finset.mem_union_left (B i) hx⟩
    have hBsub : B i ⊆ U := fun x hx ↦
      _root_.Finset.mem_biUnion.mpr ⟨i, _root_.Finset.mem_univ i,
        _root_.Finset.mem_union_right (A i) hx⟩
    have hdisjAV : ∀ T ⊆ V, Disjoint (A i) T := fun T hTV ↦ _root_.Finset.disjoint_left.mpr
      fun x hxA hxT ↦ (_root_.Finset.mem_sdiff.mp (hTV hxT)).2
        (_root_.Finset.mem_union_left (B i) hxA)
    have hE_eq : E i = V.powerset.image (A i ∪ ·) := by
      ext S
      simp only [E, _root_.Finset.mem_filter, _root_.Finset.mem_powerset, _root_.Finset.mem_image]
      constructor
      · rintro ⟨hSU, hAS, hBS⟩
        refine ⟨S \ A i, fun x hx ↦ _root_.Finset.mem_sdiff.mpr
          ⟨hSU (_root_.Finset.mem_sdiff.mp hx).1,
            fun hu ↦ (_root_.Finset.mem_union.mp hu).elim (_root_.Finset.mem_sdiff.mp hx).2
              fun hxB ↦ _root_.Finset.disjoint_left.mp hBS hxB
                (_root_.Finset.mem_sdiff.mp hx).1⟩,
          _root_.Finset.union_sdiff_of_subset hAS⟩
      · rintro ⟨T, hTV, rfl⟩
        exact ⟨_root_.Finset.union_subset hAsub (hTV.trans _root_.Finset.sdiff_subset),
          _root_.Finset.subset_union_left,
          _root_.Finset.disjoint_union_right.mpr ⟨(h.disjoint i).symm,
            _root_.Finset.disjoint_left.mpr fun x hxB hxT ↦
              (_root_.Finset.mem_sdiff.mp (hTV hxT)).2
                (_root_.Finset.mem_union_right (A i) hxB)⟩⟩
    rw [hE_eq, _root_.Finset.sum_image]
    · have hrewrite : ∑ T ∈ V.powerset, w (A i ∪ T) =
          (p ^ #(A i) * (1 - p) ^ #(B i)) *
            ∑ T ∈ V.powerset, p ^ #T * (1 - p) ^ #(V \ T) := by
        rw [_root_.Finset.mul_sum]
        refine _root_.Finset.sum_congr rfl fun T hT ↦ ?_
        have hTV : T ⊆ V := _root_.Finset.mem_powerset.mp hT
        have hdBVT : Disjoint (B i) (V \ T) := _root_.Finset.disjoint_left.mpr fun x hxB hx ↦
          (_root_.Finset.mem_sdiff.mp (_root_.Finset.mem_sdiff.mp hx).1).2
            (_root_.Finset.mem_union_right (A i) hxB)
        have hUsdiff : U \ (A i ∪ T) = B i ∪ (V \ T) := by
          ext x
          simp only [V, _root_.Finset.mem_sdiff, _root_.Finset.mem_union, not_or]
          constructor
          · rintro ⟨hxU, hxA, hxT⟩
            by_cases hxB : x ∈ B i
            · exact Or.inl hxB
            · exact Or.inr ⟨⟨hxU, hxA, hxB⟩, hxT⟩
          · rintro (hxB | ⟨⟨hxU, hxA, _⟩, hxT⟩)
            · exact ⟨hBsub hxB, fun hxA ↦ _root_.Finset.disjoint_left.mp (h.disjoint i) hxA hxB,
                fun hxT ↦ (_root_.Finset.mem_sdiff.mp (hTV hxT)).2
                  (_root_.Finset.mem_union_right (A i) hxB)⟩
            · exact ⟨hxU, hxA, hxT⟩
        dsimp only [w]
        rw [_root_.Finset.card_union_of_disjoint (hdisjAV T hTV), hUsdiff,
          _root_.Finset.card_union_of_disjoint hdBVT, pow_add, pow_add]
        ring
      rw [hrewrite, sum_powerset_binomial_weight V p, mul_one]
    · intro T₁ hT₁ T₂ hT₂ hEq
      rw [← _root_.Finset.union_sdiff_cancel_left (hdisjAV T₁ (_root_.Finset.mem_powerset.mp hT₁)),
        ← _root_.Finset.union_sdiff_cancel_left (hdisjAV T₂ (_root_.Finset.mem_powerset.mp hT₂))]
      exact congrArg (· \ A i) hEq
  calc
    ∑ i : ι, p ^ #(A i) * (1 - p) ^ #(B i)
        = ∑ i : ι, ∑ S ∈ E i, w S := _root_.Finset.sum_congr rfl fun i _ ↦ (hE_sum i).symm
    _ = ∑ S ∈ _root_.Finset.univ.biUnion E, w S :=
          (_root_.Finset.sum_biUnion fun i hi j hj hij ↦ hE_disj hi hj hij).symm
    _ ≤ ∑ S ∈ U.powerset, w S := _root_.Finset.sum_le_sum_of_subset_of_nonneg
          (fun S hS ↦
            (_root_.Finset.mem_filter.mp (_root_.Finset.mem_biUnion.mp hS).choose_spec.2).1)
          (fun S _ _ ↦ mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _))
    _ = 1 := sum_powerset_binomial_weight U p

/-- **Tuza's Weighted Skew Set-Pairs Inequality (Ordered Skew Form)**: for any finite linearly
ordered index type `ι`, any ordered skew Bollobás family `(A, B)`, and any `p ∈ [0, 1]` in a
linearly ordered commutative ring `𝕜`, `∑ i : ι, p ^ #(A i) * (1 - p) ^ #(B i) ≤ 1`. -/
theorem sum_pow_mul_one_sub_pow_le_one_of_isOrderedSkewBollobas
    {α ι 𝕜 : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {A B : ι → _root_.Finset α} (h : _root_.Finset.IsOrderedSkewBollobas A B)
    {p : 𝕜} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i : ι, p ^ #(A i) * (1 - p) ^ #(B i) ≤ 1 :=
  sum_pow_mul_one_sub_pow_le_one_of_isSkewCrossDisjointPairs h.isSkewCrossDisjointPairs hp0 hp1

end TuzaInequality

end PaperLib.Finset

section SharpnessWitnesses

/-- Concrete sharpness witness for Frankl's skew set-pairs theorem on `Fin 4` (`a = b = 2`):
the `6` complementary `2`-element subset pairs achieve exact equality `6 = (2 + 2).choose 2`. -/
theorem Finset.exists_isOrderedSkewBollobas_card_eq_choose_fin_four :
    Nontrivial (Fin 4) ∧
      ∃ A B : Fin 6 → Finset (Fin 4),
        PaperLib.Finset.IsCrossDisjointPairs A B ∧
          Finset.IsOrderedSkewBollobas A B ∧
          (∀ i, #(A i) = 2 ∧ #(B i) = 2) ∧
          6 = (2 + 2).choose 2 := by
  let A : Fin 6 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]
  let B : Fin 6 → Finset (Fin 4) := fun i ↦ Finset.univ \ A i
  have hcross : PaperLib.Finset.IsCrossDisjointPairs A B := by
    refine ⟨by decide, fun i j hij ↦ ?_⟩
    revert i j hij
    decide
  exact ⟨inferInstance, A, B, hcross, .of_isCrossDisjointPairs hcross, by decide, by decide⟩

/-- Concrete sharpness witness for Lovász's skew Bollobás subspace theorem over any field `F` in
`Fin 4 → F` (`a = b = 2`): `6` pairs of coordinate `2`-planes achieve exact equality
`6 = (2 + 2).choose 2`. -/
theorem Submodule.exists_isSkewBollobasSystem_card_eq_choose_fin_four
    (F : Type*) [Field F] :
    Nontrivial (Fin 4 → F) ∧
      ∃ A B : Fin 6 → Submodule F (Fin 4 → F),
        Submodule.IsBollobasSystem A B ∧
          Submodule.IsSkewBollobasSystem A B ∧
          (∀ i, Module.finrank F (A i) = 2 ∧ Module.finrank F (B i) = 2) ∧
          6 = (2 + 2).choose 2 := by
  let e : (Fin 4 →₀ F) ≃ₗ[F] (Fin 4 → F) := Finsupp.linearEquivFunOnFinite F F (Fin 4)
  let Aset : Fin 6 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]
  let Bset : Fin 6 → Finset (Fin 4) := fun i ↦ Finset.univ \ Aset i
  let A : Fin 6 → Submodule F (Fin 4 → F) :=
    fun i ↦ (Finsupp.supported F F (Aset i : Set (Fin 4))).map e.toLinearMap
  let B : Fin 6 → Submodule F (Fin 4 → F) :=
    fun i ↦ (Finsupp.supported F F (Bset i : Set (Fin 4))).map e.toLinearMap
  have hcross_set : PaperLib.Finset.IsCrossDisjointPairs Aset Bset := by
    refine ⟨by decide, fun i j hij ↦ ?_⟩
    revert i j hij
    decide
  have hbol : Submodule.IsBollobasSystem A B := by
    rw [Submodule.isBollobasSystem_map_iff_of_injective e.injective,
      Finsupp.isBollobasSystem_supported_iff]
    exact hcross_set
  refine ⟨inferInstance, A, B, hbol, hbol.isSkewBollobasSystem, fun i ↦ ?_, by decide⟩
  have hcard : #(Aset i) = 2 ∧ #(Bset i) = 2 := by fin_cases i <;> decide
  simp only [A, B, LinearEquiv.finrank_map_eq, Finsupp.finrank_supported_finset, hcard, and_self]

end SharpnessWitnesses
