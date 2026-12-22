module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ZetaPolynomial

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.StepanovBound
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Different.Galois
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated

/-!
# The Hasse--Weil Bound via Bombieri's Galois Double-Counting Argument

This file completes the proof of the Hasse--Weil bound for algebraic function fields over finite
fields by combining the Stepanov--Bombieri upper bound from `StepanovBound.lean` with Bombieri's
Galois base-change and double-counting argument (Stichtenoth, Section 5.2) and the Weil-root
reduction from `ZetaPolynomial.lean`:

1. **Galois double counting on unramified fibres**: given a tower $\bar{L} \le \bar{F} \le \bar{E}$
   of function fields over an algebraically closed field $\bar{k}$ with $\bar{E} / \bar{L}$ finite
   Galois, summing the Stepanov--Bombieri upper bounds over the cosets of
   $H = \mathrm{Gal}(\bar{E}/\bar{F})$ inside $G = \mathrm{Gal}(\bar{E}/\bar{L})$ yields a
   two-sided asymptotic bound on the number of Frobenius-fixed places of $\bar{F}$.
2. **Asymptotic constant-extension point-count bound**: for any algebraic function field $F / k$
   with finite exact constant field $k$, choosing a separating variable $x \in F$, forming the
   Galois closure $E / k(x)$ with exact constant field $k_1$ of degree $s = [k_1 : k]$, and
   base-changing to $\bar{k} = \overline{k_1}$ produces $|N(F \cdot k') - (q^{2 s m} + 1)| \le
   C q^{s m}$ for all sufficiently large $m$.
3. **Hasse--Weil theorem** (`TauCeti.abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt`):
   applying `abs_rationalPlaceCount_sub_le_of_asymptotic` yields
   $|N(F) - (q + 1)| \le 2 g(F) \sqrt{q}$ for every algebraic function field $F / k$ with finite
   exact constant field $k$.

## Main declarations

* `TauCeti.abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt`: the Hasse--Weil bound
  $|N(F) - (|k| + 1)| \le 2 g(F) \sqrt{|k|}$ for every function field $F / k$ over a finite exact
  constant field $k$.

## References

* E. Bombieri, *Counting points on curves over finite fields (d'après S. A. Stepanov)*, Séminaire
  Bourbaki, Exposé 430 (1972/73), Lecture Notes in Math. 383, Springer, 1974.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 5.2.3.
-/

@[expose] public section

open scoped IntermediateField TensorProduct BigOperators

universe u v

namespace TauCeti

/-! ### 1. Galois base-change and double-counting helpers -/

section GaloisHelpers

/-- A ring automorphism of `Ebar` preserving the constants `kbar` setwise and fixing `E` pointwise
preserves `kbar(S)` for every intermediate field `S` of `E / k₁`. -/
private theorem map_mem_adjoin_range_of_fixes_base {k₁ E kbar Ebar : Type*}
    [Field k₁] [Field E] [Field kbar] [Field Ebar]
    [Algebra k₁ E] [Algebra E Ebar] [Algebra kbar Ebar]
    (S : IntermediateField k₁ E) (ψ : Ebar ≃+* Ebar)
    (hconst : ∀ c : kbar, ∃ c' : kbar, ψ (algebraMap kbar Ebar c) = algebraMap kbar Ebar c')
    (hbase : ∀ e : E, ψ (algebraMap E Ebar e) = algebraMap E Ebar e)
    {z : Ebar} (hz : z ∈ IntermediateField.adjoin kbar (Set.range (algebraMap S Ebar))) :
    ψ z ∈ IntermediateField.adjoin kbar (Set.range (algebraMap S Ebar)) := by
  set Sbar : IntermediateField kbar Ebar :=
    IntermediateField.adjoin kbar (Set.range (algebraMap S Ebar))
  have hle : Sbar ≤
      { carrier := {w : Ebar | ψ w ∈ Sbar}
        mul_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul]; exact mul_mem ha hb
        one_mem' := by simp
        add_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add]; exact add_mem ha hb
        zero_mem' := by simp
        inv_mem' := fun _ ha ↦ by
          simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀]; exact inv_mem ha
        algebraMap_mem' := fun c ↦ by
          obtain ⟨c', hc'⟩ := hconst c
          simp only [Set.mem_ofPred_eq, hc']
          exact Sbar.algebraMap_mem c' : IntermediateField kbar Ebar } := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    change ψ (algebraMap E Ebar (a : E)) ∈ Sbar
    rw [hbase a.val]
    exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  exact hle hz

/-- **Galois double-counting bound on unramified fibres**: given a finite Galois tower
$L \le F \le E$ of function fields over an algebraically closed field $K$ with compatible place
automorphisms $\varphi_L, \varphi_F, \varphi_E$, uniform Stepanov--Bombieri upper bounds on
$|\mathrm{Fix}(\sigma \circ \varphi_E)|$ for all $\sigma \in \mathrm{Gal}(E / L)$ imply a
two-sided bound on $|\mathrm{Fix}(\varphi_F)| - (q_{2m} + 1)$. -/
private theorem galois_unramified_doubleCount_bound {K L F E : Type*}
    [Field K] [IsAlgClosed K] [Field L] [Field F] [Field E]
    [Algebra K L] [Algebra K F] [Algebra K E]
    [Algebra L F] [Algebra L E] [Algebra F E]
    [IsScalarTower K L F] [IsScalarTower K L E] [IsScalarTower K F E] [IsScalarTower L F E]
    [FiniteDimensional L F] [FiniteDimensional F E] [FiniteDimensional L E] [IsGalois L E]
    (hL : IsFunctionField K L) (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (φ_E : Place K E ≃ Place K E) (φ_F : Place K F ≃ Place K F)
    (φ_L : Place K L ≃ Place K L)
    (hφ_res_EF : ∀ Q : Place K E, (φ_E Q).restrict K F = φ_F (Q.restrict K F))
    (hφ_res_EL : ∀ Q : Place K E, (φ_E Q).restrict K L = φ_L (Q.restrict K L))
    (hφ_res_FL : ∀ P : Place K F, (φ_F P).restrict K L = φ_L (P.restrict K L))
    (q2m q₀ : ℕ) (hq₀_pos : 0 < q₀)
    (hFixL : {R : Place K L | φ_L R = R}.Finite ∧ {R : Place K L | φ_L R = R}.ncard = q2m + 1)
    (hFixF_fin : {P : Place K F | φ_F P = P}.Finite)
    (hSB_twist : ∀ σ : E ≃ₐ[L] E,
      {Q : Place K E | σ • φ_E Q = Q}.Finite ∧
        {Q : Place K E | σ • φ_E Q = Q}.ncard ≤ q2m + (2 * genus K E + 1) * q₀) :
    -((Nat.card (E ≃ₐ[L] E) : ℤ) *
        (({R : Place K L | 1 < R.ramificationIdxIn E}.ncard : ℤ) +
          2 * (genus K E : ℤ) + 1) * (q₀ : ℤ)) ≤
        ({P : Place K F | φ_F P = P}.ncard : ℤ) - ((q2m : ℤ) + 1) ∧
      ({P : Place K F | φ_F P = P}.ncard : ℤ) - ((q2m : ℤ) + 1) ≤
        (Nat.card (E ≃ₐ[L] E) : ℤ) *
          (({R : Place K L | 1 < R.ramificationIdxIn E}.ncard : ℤ) +
            2 * (genus K E : ℤ) + 1) * (q₀ : ℤ) := by
  classical
  have _ : IsGalois F E := IsGalois.tower_top_of_isGalois L F E
  have hcard_GL : Nat.card (E ≃ₐ[L] E) = Module.finrank L E := IsGalois.card_aut_eq_finrank L E
  have hcard_GF : Nat.card (E ≃ₐ[F] E) = Module.finrank F E := IsGalois.card_aut_eq_finrank F E
  have _ : Finite (E ≃ₐ[L] E) :=
    Nat.finite_of_card_ne_zero (hcard_GL ▸ Module.finrank_pos.ne')
  have _ : Finite (E ≃ₐ[F] E) :=
    Nat.finite_of_card_ne_zero (hcard_GF ▸ Module.finrank_pos.ne')
  let _ : Fintype (E ≃ₐ[L] E) := Fintype.ofFinite _
  let _ : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
  set B : Set (Place K L) := {R : Place K L | 1 < R.ramificationIdxIn E}
  have hB_fin : B.Finite := Place.finite_setOf_one_lt_ramificationIdxIn hE hL
  set b : ℕ := B.ncard
  set gE : ℕ := genus K E
  set dG : ℕ := Nat.card (E ≃ₐ[L] E)
  set dH : ℕ := Nat.card (E ≃ₐ[F] E)
  set N_F : ℕ := {P : Place K F | φ_F P = P}.ncard
  have hdG_pos : 0 < dG := hcard_GL ▸ Module.finrank_pos
  have hdH_pos : 0 < dH := hcard_GF ▸ Module.finrank_pos
  have hdH_le_dG : dH ≤ dG := by
    rw [hcard_GF, hcard_GL, ← Module.finrank_mul_finrank L F E]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  set U : Set (Place K L) := {R : Place K L | φ_L R = R ∧ R ∉ B}
  have hU_fin : U.Finite := hFixL.1.subset fun _ h ↦ h.1
  have hU_ge : (q2m : ℤ) + 1 - (b : ℤ) ≤ (U.ncard : ℤ) := by
    have hsub : {R : Place K L | φ_L R = R} ⊆ U ∪ B := fun R hR ↦ by
      by_cases hRB : R ∈ B
      · exact Or.inr hRB
      · exact Or.inl ⟨hR, hRB⟩
    have hle := (Set.ncard_le_ncard hsub (hU_fin.union hB_fin)).trans (Set.ncard_union_le U B)
    rw [hFixL.2] at hle
    omega
  let S : (E ≃ₐ[L] E) → Set (Place K E) :=
    fun σ ↦ {Q : Place K E | σ • φ_E Q = Q ∧ Q.restrict K L ∈ U}
  have hS_fin : ∀ σ, (S σ).Finite := fun σ ↦ (hSB_twist σ).1.subset fun _ h ↦ h.1
  have hS_le : ∀ σ, (S σ).ncard ≤ q2m + (2 * gE + 1) * q₀ := fun σ ↦
    (Set.ncard_le_ncard (fun _ (h : _ ∈ S σ) ↦ h.1) (hSB_twist σ).1).trans (hSB_twist σ).2
  -- First double-count identity: $\sum_{\sigma \in G} |S_\sigma| = |G| \cdot |U|$.
  let A_U : Set (Place K E) := {Q : Place K E | Q.restrict K L ∈ U}
  have hA_U_fin : A_U.Finite := by
    have hEq : A_U = ⋃ R ∈ U, {Q : Place K E | Q.restrict K L = R} := by
      ext Q; simp [A_U]
    rw [hEq]
    exact hU_fin.biUnion fun R _ ↦ Place.finite_setOf_restrict_eq (k' := K) K L R
  have hfib_U_card : ∀ R ∈ U, {Q : Place K E | Q.restrict K L = R}.ncard = dG := by
    intro R hRU
    obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional (k' := K) hL hE R
    dsimp only at hQ₀
    have he1 : R.ramificationIdxIn E = 1 := by
      have hpos : 0 < R.ramificationIdxIn E := Place.ramificationIdxIn_pos hE
      have hnotgt : ¬ (1 < R.ramificationIdxIn E) := hRU.2
      omega
    have heQ₀ : Place.ramificationIdx L Q₀ = 1 := by
      rw [← Place.ramificationIdxIn_eq_ramificationIdx hQ₀, he1]
    have hfQ₀ : Place.relativeDegree K L Q₀ = 1 := by
      have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree K L Q₀
      rw [Q₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hE,
        (Q₀.restrict K L).degree_eq_one_of_isAlgClosed_of_isFunctionField hL, one_mul] at hdeg
      exact hdeg.symm
    have hfund :=
      Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := K) (F := L) Q₀
    rw [hQ₀, heQ₀, hfQ₀, mul_one, mul_one, ← hcard_GL] at hfund
    exact hfund
  have hA_U_card : A_U.ncard = dG * U.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hA_U_fin, Set.ncard_eq_toFinset_card _ hU_fin]
    have hfiber : hA_U_fin.toFinset.card =
        ∑ R ∈ hU_fin.toFinset,
          (hA_U_fin.toFinset.filter fun Q ↦ Q.restrict K L = R).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext Q
        simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
        constructor
        · intro hQ; exact ⟨Q.restrict K L, hQ, hQ, rfl⟩
        · rintro ⟨_, _, hQ, _⟩; exact hQ
      · intro R₁ _ R₂ _ hne
        exact Finset.disjoint_left.mpr fun Q h₁ h₂ ↦
          hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [hfiber]
    have hterm : ∀ R ∈ hU_fin.toFinset,
        (hA_U_fin.toFinset.filter fun Q ↦ Q.restrict K L = R).card = dG := by
      intro R hR
      have hRU : R ∈ U := hU_fin.mem_toFinset.mp hR
      have hfinR := Place.finite_setOf_restrict_eq (k' := K) (F' := E) K L R
      have heqset : hA_U_fin.toFinset.filter (fun Q ↦ Q.restrict K L = R) = hfinR.toFinset := by
        ext Q
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨show Q.restrict K L ∈ U from h ▸ hRU, h⟩⟩
      rw [heqset, ← Set.ncard_eq_toFinset_card _ hfinR]
      exact hfib_U_card R hRU
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_G : ∑ σ : E ≃ₐ[L] E, (S σ).ncard = dG * U.ncard := by
    rw [← hA_U_card, Set.ncard_eq_toFinset_card _ hA_U_fin]
    have huniq_σ : ∀ Q ∈ A_U, ∃! σ : E ≃ₐ[L] E, σ • φ_E Q = Q := by
      intro Q hQU
      have hres_eq : (φ_E Q).restrict K L = Q.restrict K L := by
        rw [hφ_res_EL, hQU.1]
      obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_of_restrict_eq hres_eq
      refine ⟨σ, hσ, fun τ hτ ↦ ?_⟩
      have hhe1 : (Q.restrict K L).ramificationIdxIn E = 1 := by
        have hpos : 0 < (Q.restrict K L).ramificationIdxIn E := Place.ramificationIdxIn_pos hE
        have hnotgt : ¬ (1 < (Q.restrict K L).ramificationIdxIn E) := hQU.2
        omega
      have hstab : (τ * σ⁻¹) • Q = Q := by
        calc (τ * σ⁻¹) • Q = τ • (σ⁻¹ • (σ • φ_E Q)) := by rw [mul_smul, hσ]
          _ = τ • φ_E Q := by rw [inv_smul_smul]
          _ = Q := hτ
      have h1 := eq_one_of_smul_eq_of_ramificationIdx_eq_one hL hE hhe1 hstab
      exact eq_of_mul_inv_eq_one h1
    have hpart : hA_U_fin.toFinset = Finset.univ.biUnion fun σ ↦ (hS_fin σ).toFinset := by
      ext Q
      simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hQ
        obtain ⟨σ, hσ, _⟩ := huniq_σ Q hQ
        exact ⟨σ, hσ, hQ⟩
      · rintro ⟨_, _, hQ⟩; exact hQ
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (E ≃ₐ[L] E))
        fun σ ↦ (hS_fin σ).toFinset := by
      intro σ₁ _ σ₂ _ hne
      refine Finset.disjoint_left.mpr fun Q h₁ h₂ ↦ ?_
      rw [Set.Finite.mem_toFinset] at h₁ h₂
      exact hne ((huniq_σ Q h₁.2).unique h₁.1 h₂.1)
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun σ _ ↦ Set.ncard_eq_toFinset_card _ (hS_fin σ)
  -- Second double-count identity: for $V = \{P \in \mathrm{Fix}(\varphi_F) \mid P|_L \in U\}$,
  -- $\sum_{\tau \in H} |S_{\tau|_L}| = |H| \cdot |V|$.
  set V : Set (Place K F) := {P : Place K F | φ_F P = P ∧ P.restrict K L ∈ U}
  have hV_fin : V.Finite := hFixF_fin.subset fun _ h ↦ h.1
  let ιH : (E ≃ₐ[F] E) → (E ≃ₐ[L] E) := AlgEquiv.restrictScalars L
  have hιH_inj : Function.Injective ιH := fun _ _ h ↦
    AlgEquiv.ext fun z ↦ DFunLike.congr_fun h z
  have hιH_smul : ∀ (τ : E ≃ₐ[F] E) (Q : Place K E), ιH τ • Q = τ • Q :=
    fun _ _ ↦ rfl
  let A_V : Set (Place K E) := {Q : Place K E | Q.restrict K F ∈ V}
  have hA_V_sub : A_V ⊆ A_U := fun Q hQ ↦ by
    change Q.restrict K L ∈ U
    have hres : (Q.restrict K F).restrict K L = Q.restrict K L := Place.restrict_restrict Q
    rw [← hres]
    exact hQ.2
  have hA_V_fin : A_V.Finite := hA_U_fin.subset hA_V_sub
  have hfib_V_card : ∀ P ∈ V, {Q : Place K E | Q.restrict K F = P}.ncard = dH := by
    intro P hPV
    obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional (k' := K) hF hE P
    dsimp only at hQ₀
    have hQ₀L : Q₀.restrict K L ∈ U := by
      have hres : (Q₀.restrict K F).restrict K L = Q₀.restrict K L :=
        Place.restrict_restrict Q₀
      rw [← hres, hQ₀]
      exact hPV.2
    have hhe1 : (Q₀.restrict K L).ramificationIdxIn E = 1 := by
      have hpos : 0 < (Q₀.restrict K L).ramificationIdxIn E := Place.ramificationIdxIn_pos hE
      have hnotgt : ¬ (1 < (Q₀.restrict K L).ramificationIdxIn E) := hQ₀L.2
      omega
    have hstab_sub : Subsingleton (MulAction.stabilizer (E ≃ₐ[F] E) Q₀) := by
      refine ⟨fun ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ ↦ Subtype.ext ?_⟩
      have h1 : ιH τ₁ = 1 := eq_one_of_smul_eq_of_ramificationIdx_eq_one hL hE hhe1 h₁
      have h2 : ιH τ₂ = 1 := eq_one_of_smul_eq_of_ramificationIdx_eq_one hL hE hhe1 h₂
      exact hιH_inj (h1.trans h2.symm)
    have hstab1 : Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) Q₀) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨hstab_sub, ⟨1⟩⟩
    have horb := Place.ncard_mul_card_stabilizer_eq_finrank (k := K) (F := F) Q₀
    rw [hQ₀, hstab1, mul_one, ← hcard_GF] at horb
    exact horb
  have hA_V_card : A_V.ncard = dH * V.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hA_V_fin, Set.ncard_eq_toFinset_card _ hV_fin]
    have hfiber : hA_V_fin.toFinset.card =
        ∑ P ∈ hV_fin.toFinset,
          (hA_V_fin.toFinset.filter fun Q ↦ Q.restrict K F = P).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext Q
        simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
        constructor
        · intro hQ; exact ⟨Q.restrict K F, hQ, hQ, rfl⟩
        · rintro ⟨_, _, hQ, _⟩; exact hQ
      · intro P₁ _ P₂ _ hne
        exact Finset.disjoint_left.mpr fun Q h₁ h₂ ↦
          hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [hfiber]
    have hterm : ∀ P ∈ hV_fin.toFinset,
        (hA_V_fin.toFinset.filter fun Q ↦ Q.restrict K F = P).card = dH := by
      intro P hP
      have hPV : P ∈ V := hV_fin.mem_toFinset.mp hP
      have hfinP := Place.finite_setOf_restrict_eq (k' := K) (F' := E) K F P
      have heqset : hA_V_fin.toFinset.filter (fun Q ↦ Q.restrict K F = P) = hfinP.toFinset := by
        ext Q
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨show Q.restrict K F ∈ V from h ▸ hPV, h⟩⟩
      rw [heqset, ← Set.ncard_eq_toFinset_card _ hfinP]
      exact hfib_V_card P hPV
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_H : ∑ τ : E ≃ₐ[F] E, (S (ιH τ)).ncard = dH * V.ncard := by
    rw [← hA_V_card, Set.ncard_eq_toFinset_card _ hA_V_fin]
    have huniq_τ : ∀ Q ∈ A_V, ∃! τ : E ≃ₐ[F] E, ιH τ • φ_E Q = Q := by
      intro Q hQV
      have hres_eq : (φ_E Q).restrict K F = Q.restrict K F := by
        rw [hφ_res_EF, hQV.1]
      obtain ⟨τ, hτ⟩ := Place.exists_smul_eq_of_restrict_eq hres_eq
      have hτ_ι : ιH τ • φ_E Q = Q := hτ
      refine ⟨τ, hτ_ι, fun τ' hτ' ↦ ?_⟩
      have hQU : Q.restrict K L ∈ U := hA_V_sub hQV
      have hhe1 : (Q.restrict K L).ramificationIdxIn E = 1 := by
        have hpos : 0 < (Q.restrict K L).ramificationIdxIn E := Place.ramificationIdxIn_pos hE
        have hnotgt : ¬ (1 < (Q.restrict K L).ramificationIdxIn E) := hQU.2
        omega
      have hstab : (ιH τ' * (ιH τ)⁻¹) • Q = Q := by
        calc (ιH τ' * (ιH τ)⁻¹) • Q
            = ιH τ' • ((ιH τ)⁻¹ • (ιH τ • φ_E Q)) := by rw [mul_smul, hτ_ι]
          _ = ιH τ' • φ_E Q := by rw [inv_smul_smul]
          _ = Q := hτ'
      have h1 := eq_one_of_smul_eq_of_ramificationIdx_eq_one hL hE hhe1 hstab
      exact hιH_inj (eq_of_mul_inv_eq_one h1)
    have hpart : hA_V_fin.toFinset = Finset.univ.biUnion fun τ ↦ (hS_fin (ιH τ)).toFinset := by
      ext Q
      simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hQ
        obtain ⟨τ, hτ, _⟩ := huniq_τ Q hQ
        exact ⟨τ, hτ, hA_V_sub hQ⟩
      · rintro ⟨τ, hτ, hQU⟩
        refine ⟨?_, ?_⟩
        · have hres := congrArg (fun R : Place K E ↦ R.restrict K F) hτ
          rw [hιH_smul, Place.restrict_smul, hφ_res_EF] at hres
          exact hres
        · rwa [Place.restrict_restrict]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (E ≃ₐ[F] E))
        fun τ ↦ (hS_fin (ιH τ)).toFinset := by
      intro τ₁ _ τ₂ _ hne
      refine Finset.disjoint_left.mpr fun Q h₁ h₂ ↦ ?_
      rw [Set.Finite.mem_toFinset] at h₁ h₂
      have hQV : Q ∈ A_V := by
        refine ⟨?_, ?_⟩
        · have hres := congrArg (fun R : Place K E ↦ R.restrict K F) h₁.1
          rw [hιH_smul, Place.restrict_smul, hφ_res_EF] at hres
          exact hres
        · rw [Place.restrict_restrict]; exact h₁.2
      exact hne ((huniq_τ Q hQV).unique h₁.1 h₂.1)
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun τ _ ↦ Set.ncard_eq_toFinset_card _ (hS_fin (ιH τ))
  -- Compare $|V|$ and $N_F$, then derive the two-sided integer bound.
  have hV_le_NF : V.ncard ≤ N_F := Set.ncard_le_ncard (fun _ h ↦ h.1) hFixF_fin
  have hNF_le_V : N_F ≤ V.ncard + b * dG := by
    let W : Set (Place K F) := {P : Place K F | P.restrict K L ∈ B}
    have hW_fin : W.Finite := by
      have hEq : W = ⋃ R ∈ B, {P : Place K F | P.restrict K L = R} := by
        ext P; simp [W]
      rw [hEq]
      exact hB_fin.biUnion fun R _ ↦ Place.finite_setOf_restrict_eq (k' := K) K L R
    have hsub : {P : Place K F | φ_F P = P} ⊆ V ∪ W := fun P hP ↦ by
      by_cases hPB : P.restrict K L ∈ B
      · exact Or.inr hPB
      · refine Or.inl ⟨hP, ?_, hPB⟩
        rw [← hφ_res_FL, hP]
    have hW_card : W.ncard ≤ b * dG := by
      rw [Set.ncard_eq_toFinset_card _ hW_fin,
        show b = hB_fin.toFinset.card from Set.ncard_eq_toFinset_card _ hB_fin]
      have hfiber : hW_fin.toFinset.card =
          ∑ R ∈ hB_fin.toFinset,
            (hW_fin.toFinset.filter fun P ↦ P.restrict K L = R).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext P
          simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
          constructor
          · intro hP; exact ⟨P.restrict K L, hP, hP, rfl⟩
          · rintro ⟨_, _, hP, _⟩; exact hP
        · intro R₁ _ R₂ _ hne
          exact Finset.disjoint_left.mpr fun P h₁ h₂ ↦
            hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      rw [hfiber]
      calc ∑ R ∈ hB_fin.toFinset, (hW_fin.toFinset.filter fun P ↦ P.restrict K L = R).card
          ≤ ∑ _R ∈ hB_fin.toFinset, dG := by
            refine Finset.sum_le_sum fun R _ ↦ ?_
            have hle := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank
              (k := K) (k' := K) (F := L) (F' := F) R
              (hW_fin.toFinset.filter fun P ↦ P.restrict K L = R)
              fun P hP ↦ (Finset.mem_filter.mp hP).2
            have hcard_le : (hW_fin.toFinset.filter fun P ↦ P.restrict K L = R).card ≤
                Module.finrank L F := by
              calc _ = ∑ _P ∈ hW_fin.toFinset.filter (fun P ↦ P.restrict K L = R), 1 := by
                    simp
                _ ≤ ∑ P ∈ hW_fin.toFinset.filter (fun P ↦ P.restrict K L = R),
                    Place.ramificationIdx L P * Place.relativeDegree K L P :=
                    Finset.sum_le_sum fun P _ ↦ Nat.mul_pos (Place.ramificationIdx_pos L P)
                      (Place.one_le_relativeDegree K L P)
                _ ≤ Module.finrank L F := hle
            have hfin_le : Module.finrank L F ≤ dG := by
              rw [hcard_GL, ← Module.finrank_mul_finrank L F E]
              exact Nat.le_mul_of_pos_right _ Module.finrank_pos
            exact hcard_le.trans hfin_le
        _ = hB_fin.toFinset.card * dG := by rw [Finset.sum_const, smul_eq_mul]
    exact (Set.ncard_le_ncard hsub (hV_fin.union hW_fin)).trans
      ((Set.ncard_union_le V W).trans (Nat.add_le_add_left hW_card _))
  have hV_upper : V.ncard ≤ q2m + (2 * gE + 1) * q₀ := by
    have hsum_le : dH * V.ncard ≤ dH * (q2m + (2 * gE + 1) * q₀) := by
      rw [← hsum_H]
      calc ∑ τ : E ≃ₐ[F] E, (S (ιH τ)).ncard
          ≤ ∑ _τ : E ≃ₐ[F] E, (q2m + (2 * gE + 1) * q₀) :=
            Finset.sum_le_sum fun τ _ ↦ hS_le (ιH τ)
        _ = dH * (q2m + (2 * gE + 1) * q₀) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            exact congrArg (· * _) Nat.card_eq_fintype_card.symm
    exact Nat.le_of_mul_le_mul_left hsum_le hdH_pos
  let H_img : Finset (E ≃ₐ[L] E) := Finset.univ.image ιH
  have hH_img_card : H_img.card = dH := by
    rw [Finset.card_image_of_injective _ hιH_inj, Finset.card_univ]
    exact Nat.card_eq_fintype_card.symm
  have hsum_split : ∑ σ : E ≃ₐ[L] E, (S σ).ncard =
      (∑ σ ∈ H_img, (S σ).ncard) + ∑ σ ∈ Finset.univ \ H_img, (S σ).ncard := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1
    exact (Finset.union_sdiff_of_subset (Finset.subset_univ H_img)).symm
  have hsum_H_img : ∑ σ ∈ H_img, (S σ).ncard = dH * V.ncard := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hιH_inj h]
    exact hsum_H
  have hsum_compl_le : ∑ σ ∈ Finset.univ \ H_img, (S σ).ncard ≤
      (dG - dH) * (q2m + (2 * gE + 1) * q₀) := by
    have hcard_compl : (Finset.univ \ H_img).card = dG - dH := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ H_img), Finset.card_univ, hH_img_card]
      exact congrArg (· - dH) Nat.card_eq_fintype_card.symm
    calc ∑ σ ∈ Finset.univ \ H_img, (S σ).ncard
        ≤ ∑ _σ ∈ Finset.univ \ H_img, (q2m + (2 * gE + 1) * q₀) :=
          Finset.sum_le_sum fun σ _ ↦ hS_le σ
      _ = (dG - dH) * (q2m + (2 * gE + 1) * q₀) := by
          rw [Finset.sum_const, smul_eq_mul, hcard_compl]
  have hq₀_ge1 : (1 : ℤ) ≤ (q₀ : ℤ) := by exact_mod_cast hq₀_pos
  have hdG_ge1 : (1 : ℤ) ≤ (dG : ℤ) := by exact_mod_cast hdG_pos
  have hdH_ge1 : (1 : ℤ) ≤ (dH : ℤ) := by exact_mod_cast hdH_pos
  have hlow_int :
      -((dG : ℤ) * ((b : ℤ) + 2 * (gE : ℤ) + 1) * (q₀ : ℤ)) ≤
        (N_F : ℤ) - ((q2m : ℤ) + 1) := by
    have hcomb : (dG : ℤ) * (U.ncard : ℤ) ≤
        (dH : ℤ) * (V.ncard : ℤ) +
          ((dG : ℤ) - (dH : ℤ)) * ((q2m : ℤ) + (2 * (gE : ℤ) + 1) * (q₀ : ℤ)) := by
      have hnat : dG * U.ncard ≤ dH * V.ncard + (dG - dH) * (q2m + (2 * gE + 1) * q₀) := by
        rw [← hsum_G, hsum_split, hsum_H_img]
        exact Nat.add_le_add_left hsum_compl_le _
      have hcast : ((dG * U.ncard : ℕ) : ℤ) ≤
          ((dH * V.ncard + (dG - dH) * (q2m + (2 * gE + 1) * q₀) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hdH_le_dG] at hcast
      exact hcast
    have h1 : (dG : ℤ) * ((q2m : ℤ) + 1 - (b : ℤ)) ≤ (dG : ℤ) * (U.ncard : ℤ) :=
      mul_le_mul_of_nonneg_left hU_ge (Nat.cast_nonneg dG)
    have h2 : (dG : ℤ) * (b : ℤ) ≤ (dG : ℤ) * (b : ℤ) * (q₀ : ℤ) :=
      le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg dG) (Nat.cast_nonneg b)) hq₀_ge1
    have h3 : ((dG : ℤ) - (dH : ℤ)) * ((2 * (gE : ℤ) + 1) * (q₀ : ℤ)) ≤
        (dG : ℤ) * ((2 * (gE : ℤ) + 1) * (q₀ : ℤ)) :=
      mul_le_mul_of_nonneg_right (by omega) (mul_nonneg (by positivity) (Nat.cast_nonneg q₀))
    have h4 : (0 : ℤ) ≤ ((dG : ℤ) - (dH : ℤ)) := by omega
    have hV_low_mul : -((dG : ℤ) * ((b : ℤ) + 2 * (gE : ℤ) + 1) * (q₀ : ℤ)) ≤
        (dH : ℤ) * ((V.ncard : ℤ) - ((q2m : ℤ) + 1)) := by
      have hexp : (dG : ℤ) * ((b : ℤ) + 2 * (gE : ℤ) + 1) * (q₀ : ℤ) =
          (dG : ℤ) * (b : ℤ) * (q₀ : ℤ) +
            (dG : ℤ) * ((2 * (gE : ℤ) + 1) * (q₀ : ℤ)) := by ring
      have hrel :
          ((dG : ℤ) - (dH : ℤ)) * ((q2m : ℤ) + (2 * (gE : ℤ) + 1) * (q₀ : ℤ)) ≤
          ((dG : ℤ) - (dH : ℤ)) * ((q2m : ℤ) + 1) +
            ((dG : ℤ) - (dH : ℤ)) * ((2 * (gE : ℤ) + 1) * (q₀ : ℤ)) := by
        have : ((dG : ℤ) - (dH : ℤ)) * ((q2m : ℤ) + (2 * (gE : ℤ) + 1) * (q₀ : ℤ)) +
            ((dG : ℤ) - (dH : ℤ)) =
            ((dG : ℤ) - (dH : ℤ)) * ((q2m : ℤ) + 1) +
              ((dG : ℤ) - (dH : ℤ)) * ((2 * (gE : ℤ) + 1) * (q₀ : ℤ)) := by ring
        linarith
      have hmul : (dG : ℤ) * ((q2m : ℤ) + 1 - (b : ℤ)) =
          (dG : ℤ) * ((q2m : ℤ) + 1) - (dG : ℤ) * (b : ℤ) := by ring
      have hdiff : (dH : ℤ) * ((V.ncard : ℤ) - ((q2m : ℤ) + 1)) =
          (dH : ℤ) * (V.ncard : ℤ) + ((dG : ℤ) - (dH : ℤ)) * ((q2m : ℤ) + 1) -
            (dG : ℤ) * ((q2m : ℤ) + 1) := by ring
      linarith
    by_cases hV_ge : (q2m : ℤ) + 1 ≤ (V.ncard : ℤ)
    · have : (0 : ℤ) ≤ (N_F : ℤ) - ((q2m : ℤ) + 1) := by omega
      have hnonneg :
          (0 : ℤ) ≤ (dG : ℤ) * ((b : ℤ) + 2 * (gE : ℤ) + 1) * (q₀ : ℤ) := by
        positivity
      linarith
    · have hV_neg : (V.ncard : ℤ) - ((q2m : ℤ) + 1) ≤ 0 := by omega
      have hle1 : (dH : ℤ) * ((V.ncard : ℤ) - ((q2m : ℤ) + 1)) ≤
          1 * ((V.ncard : ℤ) - ((q2m : ℤ) + 1)) :=
        mul_le_mul_of_nonpos_right hdH_ge1 hV_neg
      omega
  have hhigh_int :
      (N_F : ℤ) - ((q2m : ℤ) + 1) ≤
        (dG : ℤ) * ((b : ℤ) + 2 * (gE : ℤ) + 1) * (q₀ : ℤ) := by
    have hNF_Z : (N_F : ℤ) ≤
        (q2m : ℤ) + (2 * (gE : ℤ) + 1) * (q₀ : ℤ) + (b : ℤ) * (dG : ℤ) := by
      have : N_F ≤ q2m + (2 * gE + 1) * q₀ + b * dG :=
        hNF_le_V.trans (Nat.add_le_add_right hV_upper _)
      exact_mod_cast this
    have h1 : (2 * (gE : ℤ) + 1) * (q₀ : ℤ) ≤
        (dG : ℤ) * ((2 * (gE : ℤ) + 1) * (q₀ : ℤ)) :=
      le_mul_of_one_le_left (mul_nonneg (by positivity) (Nat.cast_nonneg q₀)) hdG_ge1
    have h2 : (b : ℤ) * (dG : ℤ) ≤ (dG : ℤ) * (b : ℤ) * (q₀ : ℤ) := by
      rw [mul_comm (b : ℤ) (dG : ℤ)]
      exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg dG) (Nat.cast_nonneg b)) hq₀_ge1
    have hexp : (dG : ℤ) * ((b : ℤ) + 2 * (gE : ℤ) + 1) * (q₀ : ℤ) =
        (dG : ℤ) * (b : ℤ) * (q₀ : ℤ) +
          (dG : ℤ) * ((2 * (gE : ℤ) + 1) * (q₀ : ℤ)) := by ring
    linarith
  exact ⟨hlow_int, hhigh_int⟩

/-- Given the Galois base-change tower $\bar{L} \le \bar{F} \le \bar{E}$ over $\bar{k} =
\overline{k_1}$ with Frobenius-lift compatibility, every constant extension $F' = F \cdot k'$ of
degree $[k' : k] = 2 s m$ with $m \ge g(\bar{E})^2 + 3 g(\bar{E}) + 2$ satisfies the two-sided
asymptotic point-count bound. -/
private theorem asymptotic_bound_of_galois_baseChange
    {k : Type u} {F k₁ E kbar Ebar : Type v}
    [Field k] [Finite k] [Field F] [Field k₁] [Finite k₁] [Field E] [Field kbar]
    [IsAlgClosed kbar] [Field Ebar]
    [Algebra k F] [Algebra k k₁] [Algebra k kbar] [Algebra k Ebar]
    [Algebra F E] [Algebra F Ebar] [Algebra k₁ E] [Algebra k₁ kbar] [Algebra k₁ Ebar]
    [Algebra E Ebar] [Algebra kbar Ebar]
    [IsScalarTower k F Ebar] [IsScalarTower k k₁ kbar] [IsScalarTower k kbar Ebar]
    [IsScalarTower F E Ebar] [IsScalarTower k₁ E Ebar]
    [IsScalarTower k₁ kbar Ebar] [Algebra.IsAlgebraic k₁ kbar]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (hEbar : IsFunctionField kbar Ebar)
    {p f_exp s : ℕ} [Fact p.Prime] [CharP kbar p] (hf_pos : 0 < f_exp)
    (hq₁_eq : Nat.card k₁ = p ^ f_exp) (hcard_k₁ : Nat.card k₁ = (Nat.card k) ^ s)
    (L₁ F₁ : IntermediateField k₁ E)
    (hF₁_eq : F₁ = IntermediateField.adjoin k₁ (Set.range (algebraMap F E)))
    (Lbar Fbar : IntermediateField kbar Ebar)
    (hLbar_eq : Lbar = IntermediateField.adjoin kbar (Set.range (algebraMap L₁ Ebar)))
    (hFbar_eq : Fbar = IntermediateField.adjoin kbar (Set.range (algebraMap F₁ Ebar)))
    (_hLbar_le_Fbar : Lbar ≤ Fbar)
    [Algebra Lbar Fbar] [IsScalarTower kbar Lbar Fbar] [IsScalarTower Lbar Fbar Ebar]
    [FiniteDimensional Lbar Ebar] [IsGalois Lbar Ebar]
    (hLbar : IsFunctionField kbar Lbar) (hFbar : IsFunctionField kbar Fbar)
    (xE : E) (xL : Lbar) (hxL_val : (xL : Ebar) = algebraMap E Ebar xE)
    (hxL_tr : Transcendental kbar xL)
    (hLbar_gen : IntermediateField.adjoin kbar ({xL} : Set Lbar) = ⊤)
    (hΦ_lift : ∀ σ : kbar ≃ₐ[k₁] kbar, ∃ Φ : Ebar ≃ₐ[k₁] Ebar,
      (∀ c : kbar, Φ (algebraMap kbar Ebar c) = algebraMap kbar Ebar (σ c)) ∧
      (∀ e : E, Φ (algebraMap E Ebar e) = algebraMap E Ebar e))
    {m : ℕ} (hm : genus kbar Ebar ^ 2 + 3 * genus kbar Ebar + 2 ≤ m)
    {k' F' : Type v} [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
    [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k']
    (hrank_k' : Module.finrank k k' = (2 * s) * m) (hcomp_F' : constantCompositum F k' F' = ⊤) :
    |(rationalPlaceCard (hF.of_constantCompositum_eq_top hcomp_F') : ℝ) -
        ((Nat.card k : ℝ) ^ ((2 * s) * m) + 1)| ≤
      ((Nat.card (Ebar ≃ₐ[Lbar] Ebar) *
        ({R : Place kbar Lbar | 1 < R.ramificationIdxIn Ebar}.ncard +
          2 * genus kbar Ebar + 1) : ℕ) : ℝ) *
        (Real.sqrt (Nat.card k)) ^ ((2 * s) * m) := by
  classical
  have hp_prime : p.Prime := Fact.out
  let _ : Fintype k₁ := Fintype.ofFinite k₁
  set b : ℕ := {R : Place kbar Lbar | 1 < R.ramificationIdxIn Ebar}.ncard
  set gE : ℕ := genus kbar Ebar
  set dG : ℕ := Nat.card (Ebar ≃ₐ[Lbar] Ebar)
  have hm_pos : 0 < m := by omega
  set q₀ : ℕ := p ^ (f_exp * m)
  set q2m : ℕ := p ^ (2 * (f_exp * m))
  have hq₀_pos : 0 < q₀ := pow_pos hp_prime.pos _
  have hq₀_eq : q₀ = (Nat.card k) ^ (s * m) := by
    dsimp only [q₀]
    rw [pow_mul, ← hq₁_eq, hcard_k₁, ← pow_mul]
  have hq2m_eq : q2m = (Nat.card k) ^ ((2 * s) * m) := by
    dsimp only [q2m]
    rw [show 2 * (f_exp * m) = f_exp * (2 * m) by ring, pow_mul, ← hq₁_eq, hcard_k₁,
      ← pow_mul, show s * (2 * m) = (2 * s) * m by ring]
  have hq₀_gt : gE ^ 2 + 3 * gE + 1 < q₀ := by
    have h2le : 2 ≤ p := hp_prime.two_le
    have h1 : f_exp * m < 2 ^ (f_exp * m) := Nat.lt_two_pow_self
    have h2 : 2 ^ (f_exp * m) ≤ p ^ (f_exp * m) := Nat.pow_le_pow_left h2le _
    have h3 : m ≤ f_exp * m := Nat.le_mul_of_pos_left m hf_pos
    omega
  -- Construct the $q_1^{2 m}$-power Frobenius automorphism $\Phi_m$ on $\bar{E}$.
  let σ_m : kbar ≃+* kbar := iterateFrobeniusEquiv kbar p (2 * (f_exp * m))
  have hσ_m_apply : ∀ c : kbar, σ_m c = c ^ q2m := fun _ ↦ rfl
  have hσ_m_k₁ : ∀ c : k₁, σ_m (algebraMap k₁ kbar c) = algebraMap k₁ kbar c := by
    intro c
    rw [hσ_m_apply, ← map_pow]
    congr 1
    rw [show q2m = (Nat.card k₁) ^ (2 * m) by
      rw [hq₁_eq, ← pow_mul, show f_exp * (2 * m) = 2 * (f_exp * m) by ring]]
    clear * - c
    induction (2 * m) with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_mul, ih]
      have hcard := FiniteField.pow_card c
      rwa [← Nat.card_eq_fintype_card] at hcard
  let σ_m_alg : kbar ≃ₐ[k₁] kbar := AlgEquiv.ofCommutes σ_m hσ_m_k₁
  obtain ⟨Φ_m, hΦ_m_const, hΦ_m_base⟩ := hΦ_lift σ_m_alg
  have hΦ_m_symm_const : ∀ c : kbar,
      Φ_m.symm (algebraMap kbar Ebar c) = algebraMap kbar Ebar (σ_m.symm c) := fun c ↦ by
    apply Φ_m.injective
    rw [AlgEquiv.apply_symm_apply, hΦ_m_const]
    exact congrArg (algebraMap kbar Ebar) (σ_m.apply_symm_apply c).symm
  have hΦ_m_symm_base : ∀ e : E,
      Φ_m.symm (algebraMap E Ebar e) = algebraMap E Ebar e := fun e ↦ by
    apply Φ_m.injective
    rw [AlgEquiv.apply_symm_apply, hΦ_m_base]
  -- Restrict $\Phi_m$ to $\bar{L}$ and $\bar{F}$.
  have hΦ_m_Lbar : ∀ z : Ebar, z ∈ Lbar → Φ_m z ∈ Lbar := fun _ hz ↦ by
    rw [hLbar_eq] at hz ⊢
    exact map_mem_adjoin_range_of_fixes_base L₁ Φ_m.toRingEquiv
      (fun c ↦ ⟨σ_m c, hΦ_m_const c⟩) hΦ_m_base hz
  have hΦ_m_symm_Lbar : ∀ z : Ebar, z ∈ Lbar → Φ_m.symm z ∈ Lbar := fun _ hz ↦ by
    rw [hLbar_eq] at hz ⊢
    exact map_mem_adjoin_range_of_fixes_base L₁ Φ_m.symm.toRingEquiv
      (fun c ↦ ⟨σ_m.symm c, hΦ_m_symm_const c⟩) hΦ_m_symm_base hz
  have hΦ_m_Fbar : ∀ z : Ebar, z ∈ Fbar → Φ_m z ∈ Fbar := fun _ hz ↦ by
    rw [hFbar_eq] at hz ⊢
    exact map_mem_adjoin_range_of_fixes_base F₁ Φ_m.toRingEquiv
      (fun c ↦ ⟨σ_m c, hΦ_m_const c⟩) hΦ_m_base hz
  have hΦ_m_symm_Fbar : ∀ z : Ebar, z ∈ Fbar → Φ_m.symm z ∈ Fbar := fun _ hz ↦ by
    rw [hFbar_eq] at hz ⊢
    exact map_mem_adjoin_range_of_fixes_base F₁ Φ_m.symm.toRingEquiv
      (fun c ↦ ⟨σ_m.symm c, hΦ_m_symm_const c⟩) hΦ_m_symm_base hz
  let Φ_m_L : Lbar ≃+* Lbar :=
    { toFun := fun z ↦ ⟨Φ_m z.val, hΦ_m_Lbar z.val z.property⟩
      invFun := fun z ↦ ⟨Φ_m.symm z.val, hΦ_m_symm_Lbar z.val z.property⟩
      left_inv := fun z ↦ Subtype.ext (Φ_m.symm_apply_apply z.val)
      right_inv := fun z ↦ Subtype.ext (Φ_m.apply_symm_apply z.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul Φ_m x.val y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add Φ_m x.val y.val) }
  let Φ_m_F : Fbar ≃+* Fbar :=
    { toFun := fun z ↦ ⟨Φ_m z.val, hΦ_m_Fbar z.val z.property⟩
      invFun := fun z ↦ ⟨Φ_m.symm z.val, hΦ_m_symm_Fbar z.val z.property⟩
      left_inv := fun z ↦ Subtype.ext (Φ_m.symm_apply_apply z.val)
      right_inv := fun z ↦ Subtype.ext (Φ_m.apply_symm_apply z.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul Φ_m x.val y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add Φ_m x.val y.val) }
  have hΦ_m_L_const :
      ∀ c : kbar, Φ_m_L (algebraMap kbar Lbar c) = algebraMap kbar Lbar (σ_m c) :=
    fun c ↦ Subtype.ext (hΦ_m_const c)
  have hΦ_m_F_const :
      ∀ c : kbar, Φ_m_F (algebraMap kbar Fbar c) = algebraMap kbar Fbar (σ_m c) :=
    fun c ↦ Subtype.ext (hΦ_m_const c)
  let φ_E : Place kbar Ebar ≃ Place kbar Ebar :=
    Place.equivOfRingEquiv σ_m Φ_m.toRingEquiv hΦ_m_const
  let φ_F : Place kbar Fbar ≃ Place kbar Fbar := Place.equivOfRingEquiv σ_m Φ_m_F hΦ_m_F_const
  let φ_L : Place kbar Lbar ≃ Place kbar Lbar := Place.equivOfRingEquiv σ_m Φ_m_L hΦ_m_L_const
  have _ : FiniteDimensional Lbar Fbar := FiniteDimensional.left Lbar Fbar Ebar
  have _ : FiniteDimensional Fbar Ebar := FiniteDimensional.right Lbar Fbar Ebar
  have hφ_res_EF :
      ∀ Q : Place kbar Ebar, (φ_E Q).restrict kbar Fbar = φ_F (Q.restrict kbar Fbar) :=
    fun Q ↦ Place.restrict_equivOfRingEquiv σ_m Φ_m.toRingEquiv hΦ_m_const Φ_m_F
      (fun _ ↦ rfl) hΦ_m_F_const Q
  have hφ_res_EL :
      ∀ Q : Place kbar Ebar, (φ_E Q).restrict kbar Lbar = φ_L (Q.restrict kbar Lbar) :=
    fun Q ↦ Place.restrict_equivOfRingEquiv σ_m Φ_m.toRingEquiv hΦ_m_const Φ_m_L
      (fun _ ↦ rfl) hΦ_m_L_const Q
  have hφ_res_FL :
      ∀ P : Place kbar Fbar, (φ_F P).restrict kbar Lbar = φ_L (P.restrict kbar Lbar) :=
    fun P ↦ Place.restrict_equivOfRingEquiv σ_m Φ_m_F hΦ_m_F_const Φ_m_L
      (fun z ↦ Subtype.ext <| by
        change Φ_m (algebraMap Fbar Ebar (algebraMap Lbar Fbar z)) =
          algebraMap Fbar Ebar (algebraMap Lbar Fbar (Φ_m_L z))
        rw [← IsScalarTower.algebraMap_apply Lbar Fbar Ebar,
          ← IsScalarTower.algebraMap_apply Lbar Fbar Ebar]
        rfl) hΦ_m_L_const P
  -- Fixed subfield $K_r = \{c \in \bar{k} \mid c^{q_{2m}} = c\}$ and rational place counts.
  let K_r : IntermediateField k₁ kbar :=
    { carrier := {c : kbar | σ_m c = c}
      mul_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb]
      one_mem' := map_one σ_m
      add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb]
      zero_mem' := map_zero σ_m
      inv_mem' := fun _ ha ↦ by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, ha]
      algebraMap_mem' := fun c ↦ hσ_m_k₁ c }
  have hK_r_fin_card := finite_and_card_fixedBy_iterateFrobenius (K := kbar) (p := p)
    (n := 2 * (f_exp * m)) (Nat.mul_pos (by omega) (Nat.mul_pos hf_pos hm_pos))
  have _ : Finite K_r := Set.finite_coe_iff.mpr hK_r_fin_card.1
  let _ : Fintype K_r := Fintype.ofFinite K_r
  have hK_r_card : Nat.card K_r = q2m := hK_r_fin_card.2
  have hσ_fix_Kr : ∀ c : kbar, σ_m c = c ↔ c ∈ Set.range (algebraMap K_r kbar) := by
    intro c
    constructor
    · intro hc; exact ⟨⟨c, hc⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩; exact ha
  let L_r : IntermediateField K_r Lbar := IntermediateField.adjoin K_r ({xL} : Set Lbar)
  have hcomp_Lr : constantCompositum L_r kbar Lbar = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : (⊤ : IntermediateField kbar Lbar) ≤
        { carrier := (constantCompositum L_r kbar Lbar : Set Lbar)
          mul_mem' := fun ha hb ↦ mul_mem ha hb
          one_mem' := one_mem _
          add_mem' := fun ha hb ↦ add_mem ha hb
          zero_mem' := zero_mem _
          inv_mem' := fun _ ha ↦ inv_mem ha
          algebraMap_mem' := fun c ↦ algebraMap_mem_constantCompositum L_r kbar Lbar c } := by
      rw [← hLbar_gen, IntermediateField.adjoin_le_iff]
      rintro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact IntermediateField.algebraMap_mem _
        (⟨xL, IntermediateField.subset_adjoin _ _ rfl⟩ : L_r)
    exact hle IntermediateField.mem_top
  have hΦ_m_L_fix_Lr : ∀ z : L_r, Φ_m_L (algebraMap L_r Lbar z) = algebraMap L_r Lbar z := by
    intro z
    rcases z with ⟨z, hz⟩
    let fixL : IntermediateField K_r Lbar :=
      { carrier := {w : Lbar | Φ_m_L w = w}
        mul_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb]
        one_mem' := map_one _
        add_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb]
        zero_mem' := map_zero _
        inv_mem' := fun _ ha ↦ by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, ha]
        algebraMap_mem' := fun ⟨c, hc⟩ ↦ by
          change Φ_m_L (algebraMap kbar Lbar c) = algebraMap kbar Lbar c
          rw [hΦ_m_L_const, hc] }
    have hle : L_r ≤ fixL := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w hw
      rw [Set.mem_singleton_iff.mp hw]
      apply Subtype.ext
      change Φ_m xL.val = xL.val
      rw [hxL_val, hΦ_m_base xE]
    exact hle hz
  have hxLr_tr : Transcendental K_r xL := hxL_tr.restrictScalars (algebraMap K_r kbar).injective
  have hL_r_ff : IsFunctionField K_r L_r := hxLr_tr.isFunctionField_adjoin
  have hFixL := fixedPlaces_finite_and_ncard_eq_rationalPlaceCount (k := K_r) (K := kbar)
    (F := L_r) (F' := Lbar) hL_r_ff hcomp_Lr σ_m hσ_fix_Kr Φ_m_L hΦ_m_L_const hΦ_m_L_fix_Lr
  have hFixL' : {R : Place kbar Lbar | φ_L R = R}.Finite ∧
      {R : Place kbar Lbar | φ_L R = R}.ncard = q2m + 1 :=
    ⟨hFixL.1, by rw [hFixL.2, rationalPlaceCount_adjoin_transcendental hxLr_tr, hK_r_card]⟩
  -- Build $F_r = F \cdot K_r \le \bar{F}$ and equate its rational places with $F'$.
  have hF_mem_Fbar : ∀ y : F, algebraMap F Ebar y ∈ Fbar := fun y ↦ by
    rw [hFbar_eq]
    have hy₁ : algebraMap F E y ∈ F₁ := by
      rw [hF₁_eq]; exact IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩
    have heq : algebraMap F Ebar y = algebraMap F₁ Ebar ⟨algebraMap F E y, hy₁⟩ :=
      IsScalarTower.algebraMap_apply F E Ebar y
    rw [heq]
    exact IntermediateField.subset_adjoin _ _ ⟨⟨algebraMap F E y, hy₁⟩, rfl⟩
  let _ : Algebra F Fbar := ((algebraMap F Ebar).codRestrict Fbar hF_mem_Fbar).toAlgebra
  have _ : IsScalarTower k F Fbar := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap k Ebar c = algebraMap F Ebar (algebraMap k F c)
    exact IsScalarTower.algebraMap_apply k F Ebar c
  have _ : IsScalarTower k K_r Fbar := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap k Ebar c = algebraMap kbar Ebar (algebraMap k kbar c)
    exact IsScalarTower.algebraMap_apply k kbar Ebar c
  have _ : IsScalarTower K_r kbar Fbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let F_r : IntermediateField K_r Fbar :=
    IntermediateField.adjoin K_r (Set.range (algebraMap F Fbar))
  let _ : Algebra F F_r :=
    ((algebraMap F Fbar).codRestrict F_r fun y ↦
      IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩).toAlgebra
  have _ : IsScalarTower k F F_r := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap k Fbar c = algebraMap F Fbar (algebraMap k F c)
    exact IsScalarTower.algebraMap_apply k F Fbar c
  have _ : IsScalarTower k K_r F_r := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap k Fbar c = algebraMap K_r Fbar (algebraMap k K_r c)
    exact IsScalarTower.algebraMap_apply k K_r Fbar c
  have _ : IsScalarTower F F_r Fbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hcomp_Fr_k : constantCompositum F K_r F_r = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    let subFr : IntermediateField K_r Fbar :=
      { carrier :=
          {w : Fbar | ∃ hw : w ∈ F_r, (⟨w, hw⟩ : F_r) ∈ constantCompositum F K_r F_r}
        mul_mem' := by
          rintro _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact ⟨mul_mem ha hb, mul_mem ha' hb'⟩
        one_mem' := ⟨one_mem _, one_mem _⟩
        add_mem' := by
          rintro _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact ⟨add_mem ha hb, add_mem ha' hb'⟩
        zero_mem' := ⟨zero_mem _, zero_mem _⟩
        inv_mem' := by rintro _ ⟨ha, ha'⟩; exact ⟨inv_mem ha, inv_mem ha'⟩
        algebraMap_mem' := fun c ↦
          ⟨F_r.algebraMap_mem c, algebraMap_mem_constantCompositum F K_r F_r c⟩ }
    have hle : F_r ≤ subFr := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨y, rfl⟩
      exact ⟨IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩,
        IntermediateField.algebraMap_mem (constantCompositum F K_r F_r) y⟩
    exact (hle hz).2
  have hcomp_Fr_kbar : constantCompositum F_r kbar Fbar = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    let subFbar : IntermediateField kbar Ebar :=
      { carrier := {w : Ebar | ∃ hw : w ∈ Fbar,
          (⟨w, hw⟩ : Fbar) ∈ constantCompositum F_r kbar Fbar}
        mul_mem' := by
          rintro _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact ⟨mul_mem ha hb, mul_mem ha' hb'⟩
        one_mem' := ⟨one_mem _, one_mem _⟩
        add_mem' := by
          rintro _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact ⟨add_mem ha hb, add_mem ha' hb'⟩
        zero_mem' := ⟨zero_mem _, zero_mem _⟩
        inv_mem' := by rintro _ ⟨ha, ha'⟩; exact ⟨inv_mem ha, inv_mem ha'⟩
        algebraMap_mem' := fun c ↦
          ⟨Fbar.algebraMap_mem c, algebraMap_mem_constantCompositum F_r kbar Fbar c⟩ }
    have hle : Fbar ≤ subFbar := by
      conv_lhs => rw [hFbar_eq]
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      let subF₁ : IntermediateField k₁ E :=
        { carrier := {u : E | ∃ hu : algebraMap E Ebar u ∈ Fbar,
            (⟨algebraMap E Ebar u, hu⟩ : Fbar) ∈ constantCompositum F_r kbar Fbar}
          mul_mem' := by
            rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
            have hab : algebraMap E Ebar (a * b) ∈ Fbar := by
              rw [map_mul]; exact mul_mem ha hb
            refine ⟨hab, ?_⟩
            have : (⟨algebraMap E Ebar (a * b), hab⟩ : Fbar) = ⟨_, ha⟩ * ⟨_, hb⟩ :=
              Subtype.ext (map_mul _ a b)
            rw [this]; exact mul_mem ha' hb'
          one_mem' := ⟨by rw [map_one]; exact one_mem _, by
            have : (⟨algebraMap E Ebar 1, by rw [map_one]; exact one_mem _⟩ : Fbar) = 1 :=
              Subtype.ext (map_one _)
            rw [this]; exact one_mem _⟩
          add_mem' := by
            rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
            have hab : algebraMap E Ebar (a + b) ∈ Fbar := by
              rw [map_add]; exact add_mem ha hb
            refine ⟨hab, ?_⟩
            have : (⟨algebraMap E Ebar (a + b), hab⟩ : Fbar) = ⟨_, ha⟩ + ⟨_, hb⟩ :=
              Subtype.ext (map_add _ a b)
            rw [this]; exact add_mem ha' hb'
          zero_mem' := ⟨by rw [map_zero]; exact zero_mem _, by
            have : (⟨algebraMap E Ebar 0, by rw [map_zero]; exact zero_mem _⟩ : Fbar) = 0 :=
              Subtype.ext (map_zero _)
            rw [this]; exact zero_mem _⟩
          inv_mem' := by
            rintro a ⟨ha, ha'⟩
            have hinv : algebraMap E Ebar a⁻¹ ∈ Fbar := by
              rw [map_inv₀]; exact inv_mem ha
            refine ⟨hinv, ?_⟩
            have : (⟨algebraMap E Ebar a⁻¹, hinv⟩ : Fbar) = ⟨_, ha⟩⁻¹ :=
              Subtype.ext (map_inv₀ _ a)
            rw [this]; exact inv_mem ha'
          algebraMap_mem' := fun c ↦ by
            have hcE : algebraMap E Ebar (algebraMap k₁ E c) =
                algebraMap kbar Ebar (algebraMap k₁ kbar c) := by
              rw [← IsScalarTower.algebraMap_apply k₁ E Ebar,
                IsScalarTower.algebraMap_apply k₁ kbar Ebar]
            have hcmem : algebraMap E Ebar (algebraMap k₁ E c) ∈ Fbar :=
              hcE ▸ Fbar.algebraMap_mem (algebraMap k₁ kbar c)
            refine ⟨hcmem, ?_⟩
            have : (⟨algebraMap E Ebar (algebraMap k₁ E c), hcmem⟩ : Fbar) =
                algebraMap kbar Fbar (algebraMap k₁ kbar c) := Subtype.ext hcE
            rw [this]
            exact algebraMap_mem_constantCompositum F_r kbar Fbar _ }
      have hF₁_le : F₁ ≤ subF₁ := by
        conv_lhs => rw [hF₁_eq]
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨a, rfl⟩
        have haFbar : algebraMap E Ebar (algebraMap F E a) ∈ Fbar := by
          rw [← IsScalarTower.algebraMap_apply F E Ebar]; exact hF_mem_Fbar a
        refine ⟨haFbar, ?_⟩
        have hmemFr : (⟨algebraMap E Ebar (algebraMap F E a), haFbar⟩ : Fbar) ∈ F_r := by
          have : (⟨algebraMap E Ebar (algebraMap F E a), haFbar⟩ : Fbar) =
              algebraMap F Fbar a :=
            Subtype.ext (IsScalarTower.algebraMap_apply F E Ebar a).symm
          rw [this]
          exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
        exact IntermediateField.algebraMap_mem (constantCompositum F_r kbar Fbar)
          (⟨_, hmemFr⟩ : F_r)
      exact hF₁_le hy
    exact (hle hz).2
  have hΦ_m_F_fix_Fr : ∀ z : F_r, Φ_m_F (algebraMap F_r Fbar z) = algebraMap F_r Fbar z := by
    intro z
    rcases z with ⟨z, hz⟩
    let fixF : IntermediateField K_r Fbar :=
      { carrier := {w : Fbar | Φ_m_F w = w}
        mul_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb]
        one_mem' := map_one _
        add_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb]
        zero_mem' := map_zero _
        inv_mem' := fun _ ha ↦ by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, ha]
        algebraMap_mem' := fun ⟨c, hc⟩ ↦ by
          change Φ_m_F (algebraMap kbar Fbar c) = algebraMap kbar Fbar c
          rw [hΦ_m_F_const, hc] }
    have hle : F_r ≤ fixF := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨y, rfl⟩
      apply Subtype.ext
      change Φ_m (algebraMap F Ebar y) = algebraMap F Ebar y
      rw [IsScalarTower.algebraMap_apply F E Ebar, hΦ_m_base]
    exact hle hz
  have hF_r_ff : IsFunctionField K_r F_r := hF.of_constantCompositum_eq_top hcomp_Fr_k
  have hFixF := fixedPlaces_finite_and_ncard_eq_rationalPlaceCount (k := K_r) (K := kbar)
    (F := F_r) (F' := Fbar) hF_r_ff hcomp_Fr_kbar σ_m hσ_fix_Kr Φ_m_F hΦ_m_F_const
    hΦ_m_F_fix_Fr
  have _ : Finite k' := Module.finite_of_finite k
  let _ : Fintype k' := Fintype.ofFinite k'
  have hk'_card : Nat.card k' = q2m := by
    rw [Module.natCard_eq_pow_finrank (K := k) (V := k'), hrank_k', hq2m_eq]
  let ι_k' : k' →ₐ[k] kbar := IsAlgClosed.lift
  have hι_mem : ∀ c : k', ι_k' c ∈ K_r := fun c ↦ by
    change σ_m (ι_k' c) = ι_k' c
    rw [hσ_m_apply, ← map_pow, ← hk'_card, Nat.card_eq_fintype_card, FiniteField.pow_card]
  let e_k'_hom : k' →ₐ[k] K_r :=
    { toFun := fun c ↦ ⟨ι_k' c, hι_mem c⟩
      map_one' := Subtype.ext (map_one ι_k')
      map_mul' := fun a b ↦ Subtype.ext (map_mul ι_k' a b)
      map_zero' := Subtype.ext (map_zero ι_k')
      map_add' := fun a b ↦ Subtype.ext (map_add ι_k' a b)
      commutes' := fun c ↦ Subtype.ext (ι_k'.commutes c) }
  have he_k'_bij : Function.Bijective e_k'_hom := by
    have hcard_eq : Fintype.card k' = Fintype.card K_r := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hk'_card, hK_r_card]
    exact (Fintype.bijective_iff_injective_and_card e_k'_hom).mpr
      ⟨RingHom.injective e_k'_hom.toRingHom, hcard_eq⟩
  let e_k' : k' ≃ₐ[k] K_r := AlgEquiv.ofBijective e_k'_hom he_k'_bij
  have hN_eq : rationalPlaceCard (hF.of_constantCompositum_eq_top hcomp_F') =
      {P : Place kbar Fbar | φ_F P = P}.ncard := by
    rw [hFixF.2]
    exact rationalPlaceCount_eq_of_constantCompositum_equiv hF hex hcomp_F' hcomp_Fr_k e_k'
  -- Stepanov--Bombieri bound for every twisted Frobenius $\sigma \circ \varphi_E$.
  have hSB_twist : ∀ σ : Ebar ≃ₐ[Lbar] Ebar,
      {Q : Place kbar Ebar | σ • φ_E Q = Q}.Finite ∧
        {Q : Place kbar Ebar | σ • φ_E Q = Q}.ncard ≤ q2m + (2 * gE + 1) * q₀ := by
    intro σ
    let ψ_σ : Ebar ≃+* Ebar := Φ_m.toRingEquiv.trans σ.toRingEquiv
    have hψ_σ_const :
        ∀ c : kbar, ψ_σ (algebraMap kbar Ebar c) = algebraMap kbar Ebar (σ_m c) := by
      intro c
      change σ (Φ_m (algebraMap kbar Ebar c)) = algebraMap kbar Ebar (σ_m c)
      rw [hΦ_m_const, IsScalarTower.algebraMap_apply kbar Lbar Ebar, σ.commutes,
        ← IsScalarTower.algebraMap_apply kbar Lbar Ebar]
      rfl
    have hset_eq : {Q : Place kbar Ebar | σ • φ_E Q = Q} =
        {Q : Place kbar Ebar | Place.equivOfRingEquiv σ_m ψ_σ hψ_σ_const Q = Q} := by
      ext Q
      simp only [Set.mem_ofPred_eq]
      have hact : Place.equivOfRingEquiv σ_m ψ_σ hψ_σ_const Q = σ • φ_E Q := by
        apply Place.ext
        apply Valuation.ext
        intro z
        rw [Place.valuation_equivOfRingEquiv, Place.valuation_smul,
          Place.valuation_equivOfRingEquiv]
        rfl
      rw [hact]
    rw [hset_eq]
    exact finite_and_ncard_fixedPlaces_le (K := kbar) (E := Ebar) hEbar (p := p) (e := f_exp * m)
      hq₀_gt σ_m hσ_m_apply ψ_σ hψ_σ_const
  -- Apply Galois double counting and cast the integer bound to $\mathbb{R}$.
  obtain ⟨hlow_int, hhigh_int⟩ := galois_unramified_doubleCount_bound hLbar hFbar hEbar
    φ_E φ_F φ_L hφ_res_EF hφ_res_EL hφ_res_FL q2m q₀ hq₀_pos hFixL' hFixF.1 hSB_twist
  set N_F : ℕ := {P : Place kbar Fbar | φ_F P = P}.ncard
  have hq2m_R : ((Nat.card k : ℝ) ^ ((2 * s) * m)) = (q2m : ℝ) := by
    rw [hq2m_eq, Nat.cast_pow]
  rw [hN_eq, hq2m_R]
  have hsqrt_pow : (Real.sqrt (Nat.card k)) ^ ((2 * s) * m) = (q₀ : ℝ) := by
    rw [show (2 * s) * m = 2 * (s * m) by ring, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg _), ← Nat.cast_pow, ← hq₀_eq]
  rw [hsqrt_pow, abs_le]
  have hlow_R : -(((dG * (b + 2 * gE + 1) : ℕ) : ℝ) * (q₀ : ℝ)) ≤
      (N_F : ℝ) - ((q2m : ℝ) + 1) := by
    have hcast : (-((dG : ℤ) * ((b : ℤ) + 2 * (gE : ℤ) + 1) * (q₀ : ℤ)) : ℝ) ≤
        ((N_F : ℤ) - ((q2m : ℤ) + 1) : ℝ) := by exact_mod_cast hlow_int
    push_cast at hcast ⊢
    linarith
  have hhigh_R : (N_F : ℝ) - ((q2m : ℝ) + 1) ≤
      ((dG * (b + 2 * gE + 1) : ℕ) : ℝ) * (q₀ : ℝ) := by
    have hcast : ((N_F : ℤ) - ((q2m : ℤ) + 1) : ℝ) ≤
        (((dG : ℤ) * ((b : ℤ) + 2 * (gE : ℤ) + 1) * (q₀ : ℤ)) : ℝ) := by
      exact_mod_cast hhigh_int
    push_cast at hcast ⊢
    linarith
  exact ⟨hlow_R, hhigh_R⟩

end GaloisHelpers

/-! ### 2. Asymptotic point-count bound via Galois closure and constant base change -/

section GaloisAsymptotic

/-- Given a Galois closure $E / k_1$ over the exact constant field $k_1$ of degree $s = [k_1 : k]$
containing $L_1 = k_1(x) \le F_1 = k_1 \cdot F \le E$, base-changing to $\bar{k} = \overline{k_1}$
produces the two-sided asymptotic point-count bound for constant extensions of $F / k$. -/
private theorem asymptotic_bound_of_galois_closure {k : Type u} {F k₁ E : Type v}
    [Field k] [Finite k] [Field F] [Field k₁] [Finite k₁] [Field E]
    [Algebra k F] [Algebra k k₁] [Algebra k E] [Algebra F E] [Algebra k₁ E]
    [IsScalarTower k F E] [IsScalarTower k k₁ E]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F]
    (hE₁ : IsFunctionField k₁ E) (hexE₁ : IsIntegrallyClosedIn k₁ E)
    [Algebra.IsGeometricallyReduced k₁ E]
    {p f_exp s : ℕ} [Fact p.Prime] [CharP k₁ p] (hf_pos : 0 < f_exp) (hs_pos : 0 < s)
    (hq₁_eq : Nat.card k₁ = p ^ f_exp) (hcard_k₁ : Nat.card k₁ = (Nat.card k) ^ s)
    (xE : E) (hxE_tr : Transcendental k₁ xE)
    (L₁ F₁ : IntermediateField k₁ E)
    (hL₁_eq : L₁ = IntermediateField.adjoin k₁ ({xE} : Set E))
    (hF₁_eq : F₁ = IntermediateField.adjoin k₁ (Set.range (algebraMap F E)))
    (_hL₁_le_F₁ : L₁ ≤ F₁)
    [Algebra L₁ F₁] [IsScalarTower L₁ F₁ E]
    [FiniteDimensional L₁ E] [IsGalois L₁ E] :
    ∃ (s' m₀ : ℕ) (C : ℝ), 0 < s' ∧ 0 ≤ C ∧
      ∀ m : ℕ, m₀ ≤ m →
        ∀ (k' : Type v) (F' : Type v) [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
          [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
          [FiniteDimensional k k'] [FiniteDimensional F F'],
          Module.finrank k k' = (2 * s') * m → (hcomp : constantCompositum F k' F' = ⊤) →
          |(rationalPlaceCard (hF.of_constantCompositum_eq_top hcomp) : ℝ) -
              ((Nat.card k : ℝ) ^ ((2 * s') * m) + 1)| ≤
            C * (Real.sqrt (Nat.card k)) ^ ((2 * s') * m) := by
  classical
  -- Base-change $E / k_1$ to $\bar{k} = \overline{k_1}$ via $\bar{E} = E \otimes_{k_1} \bar{k}$.
  let kbar : Type v := AlgebraicClosure k₁
  have _ : CharP kbar p := charP_of_injective_algebraMap (algebraMap k₁ kbar).injective p
  have _ : IsDomain (E ⊗[k₁] kbar) :=
    isDomain_tensorProduct_of_isGeometricallyReduced hexE₁ kbar
  let Ebar : Type v := E ⊗[k₁] kbar
  let _ : Field Ebar :=
    (Algebra.TensorProduct.isField_of_isAlgebraic k₁ E kbar (.inr inferInstance)).toField
  let _ : Algebra kbar Ebar := Algebra.TensorProduct.rightAlgebra
  have _ : IsScalarTower k₁ kbar Ebar := Algebra.TensorProduct.right_isScalarTower
  have _ : IsScalarTower k k₁ kbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k kbar Ebar := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k k₁ kbar,
      ← IsScalarTower.algebraMap_apply k₁ kbar Ebar,
      ← IsScalarTower.algebraMap_apply k k₁ Ebar]
  have hcomp_Ebar : constantCompositum E kbar Ebar = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine TensorProduct.inductionOn (motive := fun w : E ⊗[k₁] kbar ↦
        w ∈ constantCompositum E kbar Ebar) z (fun e c ↦ ?_) (fun u v hu hv ↦ add_mem hu hv)
    have htmul : e ⊗ₜ[k₁] c = algebraMap E Ebar e * algebraMap kbar Ebar c := by
      change e ⊗ₜ[k₁] c = (e ⊗ₜ[k₁] (1 : kbar)) * ((1 : E) ⊗ₜ[k₁] c)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [htmul]
    exact mul_mem (IntermediateField.algebraMap_mem _ e)
      (algebraMap_mem_constantCompositum E kbar Ebar c)
  have hEbar : IsFunctionField kbar Ebar := hE₁.of_constantCompositum_eq_top hcomp_Ebar
  let Lbar : IntermediateField kbar Ebar :=
    IntermediateField.adjoin kbar (Set.range (algebraMap L₁ Ebar))
  let Fbar : IntermediateField kbar Ebar :=
    IntermediateField.adjoin kbar (Set.range (algebraMap F₁ Ebar))
  have _ : IsScalarTower L₁ F₁ Ebar := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap E Ebar (algebraMap L₁ E a) =
      algebraMap E Ebar (algebraMap F₁ E (algebraMap L₁ F₁ a))
    rw [← IsScalarTower.algebraMap_apply L₁ F₁ E]
  have hLbar_le_Fbar : Lbar ≤ Fbar := by
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨a, rfl⟩
    refine ⟨algebraMap L₁ F₁ a, ?_⟩
    exact (IsScalarTower.algebraMap_apply L₁ F₁ Ebar a).symm
  let _ : Algebra Lbar Fbar := (IntermediateField.inclusion hLbar_le_Fbar).toRingHom.toAlgebra
  have _ : IsScalarTower kbar Lbar Fbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Lbar Fbar Ebar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hLbar_sub : Lbar.toSubfield = (constantCompositum L₁ kbar Ebar).toSubfield := by
    rw [constantCompositum_def, IntermediateField.adjoin_toSubfield,
      IntermediateField.adjoin_toSubfield, Set.union_comm]
  let eLbar : Lbar ≃+* constantCompositum L₁ kbar Ebar := RingEquiv.subfieldCongr hLbar_sub
  have hrank_Lbar : Module.finrank Lbar Ebar = Module.finrank L₁ E := by
    have h1 := finrank_over_constantCompositum_eq_finrank_of_constantCompositum_eq_top
      (k := k₁) (k' := kbar) (F := E) (F' := Ebar) (E := L₁) hexE₁ hcomp_Ebar
    have h2 : Module.finrank Lbar Ebar = Module.finrank (constantCompositum L₁ kbar Ebar) Ebar :=
      Algebra.finrank_eq_of_equiv_equiv eLbar (RingEquiv.refl Ebar) (RingHom.ext fun _ ↦ rfl)
    exact h2.trans h1
  have _ : FiniteDimensional Lbar Ebar :=
    Module.finite_of_finrank_pos (hrank_Lbar ▸ Module.finrank_pos)
  have _ : FiniteDimensional Lbar Fbar := FiniteDimensional.left Lbar Fbar Ebar
  have hxE_mem_L₁ : xE ∈ L₁ :=
    hL₁_eq ▸ IntermediateField.subset_adjoin k₁ {xE} (Set.mem_singleton xE)
  let xL : Lbar := ⟨algebraMap E Ebar xE,
    IntermediateField.subset_adjoin _ _ ⟨⟨xE, hxE_mem_L₁⟩, rfl⟩⟩
  have hxL_tr : Transcendental kbar xL := by
    have htrE : Transcendental kbar (algebraMap E Ebar xE) :=
      (Algebra.IsAlgebraic.transcendental_iff k₁ kbar).mp
        ((transcendental_algebraMap_iff (algebraMap E Ebar).injective).mpr hxE_tr)
    exact (transcendental_algebraMap_iff (algebraMap Lbar Ebar).injective).mp htrE
  have hLbar_gen : IntermediateField.adjoin kbar ({xL} : Set Lbar) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hle : Lbar ≤ (IntermediateField.adjoin kbar ({xL} : Set Lbar)).map
        (IsScalarTower.toAlgHom kbar Lbar Ebar) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      have hL₁le : L₁ ≤
          (((IntermediateField.adjoin kbar ({xL} : Set Lbar)).map
            (IsScalarTower.toAlgHom kbar Lbar Ebar)).restrictScalars k₁).comap
            (IsScalarTower.toAlgHom k₁ E Ebar) := by
        rw [hL₁_eq, IntermediateField.adjoin_le_iff]
        rintro w hw
        rw [Set.mem_singleton_iff.mp hw]
        exact ⟨xL, IntermediateField.subset_adjoin _ _ rfl, rfl⟩
      exact hL₁le hy
    obtain ⟨w, hw, hweq⟩ := hle hz
    have : w = ⟨z, hz⟩ := Subtype.ext hweq
    rwa [← this]
  have _ : FiniteDimensional kbar⟮xL⟯ Lbar :=
    Module.Finite.of_surjective (Algebra.linearMap kbar⟮xL⟯ Lbar) fun y ↦
      ⟨⟨y, hLbar_gen ▸ IntermediateField.mem_top⟩, rfl⟩
  have hLbar : IsFunctionField kbar Lbar := IsFunctionField.of_finiteDimensional_adjoin hxL_tr
  have hFbar : IsFunctionField kbar Fbar := hLbar.finite_extension
  -- Lift `Gal(E / L₁)` to `Gal(Ebar / Lbar)` to obtain `IsGalois Lbar Ebar`.
  let liftL : (E ≃ₐ[L₁] E) →* (Ebar ≃ₐ[Lbar] Ebar) :=
    { toFun := fun σ ↦
        let f := Algebra.TensorProduct.congr (σ.restrictScalars k₁)
          (AlgEquiv.refl : kbar ≃ₐ[k₁] kbar)
        AlgEquiv.ofCommutes f.toRingEquiv fun ⟨z, hz⟩ ↦ by
          let fixLbar : IntermediateField kbar Ebar :=
            { carrier := {w : Ebar | f w = w}
              mul_mem' := fun ha hb ↦ by
                simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb]
              one_mem' := map_one f
              add_mem' := fun ha hb ↦ by
                simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb]
              zero_mem' := map_zero f
              inv_mem' := fun _ ha ↦ by
                simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, ha]
              algebraMap_mem' := fun c ↦ by
                change f (1 ⊗ₜ[k₁] c) = 1 ⊗ₜ[k₁] c
                simp [f] }
          have hfix : Lbar ≤ fixLbar := by
            rw [IntermediateField.adjoin_le_iff]
            rintro _ ⟨a, rfl⟩
            change f ((a : E) ⊗ₜ[k₁] (1 : kbar)) = (a : E) ⊗ₜ[k₁] (1 : kbar)
            simp only [f, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
              AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq, AlgEquiv.restrictScalars_apply]
            exact congrArg (· ⊗ₜ[k₁] (1 : kbar)) (σ.commutes a)
          exact hfix hz
      map_one' := AlgEquiv.ext fun z ↦
        TensorProduct.inductionOn (motive := fun w : E ⊗[k₁] kbar ↦
            Algebra.TensorProduct.congr ((1 : E ≃ₐ[L₁] E).restrictScalars k₁)
              (AlgEquiv.refl : kbar ≃ₐ[k₁] kbar) w = w) z
          (fun e c ↦ by
            simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
              AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq, AlgEquiv.restrictScalars_apply,
              AlgEquiv.one_apply])
          (fun u v hu hv ↦ by rw [map_add, hu, hv])
      map_mul' := fun σ τ ↦ AlgEquiv.ext fun z ↦
        TensorProduct.inductionOn (motive := fun w : E ⊗[k₁] kbar ↦
            Algebra.TensorProduct.congr ((σ * τ).restrictScalars k₁)
              (AlgEquiv.refl : kbar ≃ₐ[k₁] kbar) w =
            Algebra.TensorProduct.congr (σ.restrictScalars k₁)
              (AlgEquiv.refl : kbar ≃ₐ[k₁] kbar)
              (Algebra.TensorProduct.congr (τ.restrictScalars k₁)
                (AlgEquiv.refl : kbar ≃ₐ[k₁] kbar) w)) z
          (fun e c ↦ by
            simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
              AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq, AlgEquiv.restrictScalars_apply,
              AlgEquiv.mul_apply])
          (fun u v hu hv ↦ by rw [map_add, map_add, map_add, hu, hv]) }
  have hliftL_inj : Function.Injective liftL := by
    intro σ τ h
    ext e
    have h1 := DFunLike.congr_fun h (e ⊗ₜ[k₁] (1 : kbar))
    change (σ e) ⊗ₜ[k₁] (1 : kbar) = (τ e) ⊗ₜ[k₁] (1 : kbar) at h1
    exact (algebraMap E Ebar).injective h1
  have hcard_GL : Nat.card (Ebar ≃ₐ[Lbar] Ebar) = Module.finrank Lbar Ebar := by
    refine le_antisymm (card_algEquiv_le_finrank Lbar Ebar) ?_
    calc Module.finrank Lbar Ebar = Module.finrank L₁ E := hrank_Lbar
      _ = Nat.card (E ≃ₐ[L₁] E) := (IsGalois.card_aut_eq_finrank L₁ E).symm
      _ ≤ Nat.card (Ebar ≃ₐ[Lbar] Ebar) := Nat.card_le_card_of_injective liftL hliftL_inj
  have _ : IsGalois Lbar Ebar := IsGalois.of_card_aut_eq_finrank Lbar Ebar hcard_GL
  have hΦ_lift : ∀ σ : kbar ≃ₐ[k₁] kbar, ∃ Φ : Ebar ≃ₐ[k₁] Ebar,
      (∀ c : kbar, Φ (algebraMap kbar Ebar c) = algebraMap kbar Ebar (σ c)) ∧
      (∀ e : E, Φ (algebraMap E Ebar e) = algebraMap E Ebar e) := fun σ ↦
    ⟨Algebra.TensorProduct.congr AlgEquiv.refl σ,
      fun c ↦ by change (1 : E) ⊗ₜ[k₁] σ c = (1 : E) ⊗ₜ[k₁] σ c; rfl,
      fun e ↦ by change e ⊗ₜ[k₁] σ 1 = e ⊗ₜ[k₁] (1 : kbar); rw [map_one]⟩
  refine ⟨s, genus kbar Ebar ^ 2 + 3 * genus kbar Ebar + 2,
    ((Nat.card (Ebar ≃ₐ[Lbar] Ebar) *
      ({R : Place kbar Lbar | 1 < R.ramificationIdxIn Ebar}.ncard +
        2 * genus kbar Ebar + 1) : ℕ) : ℝ),
    hs_pos, Nat.cast_nonneg _, fun m hm k' F' _ _ _ _ _ _ _ _ _ _ hrank_k' hcomp_F' ↦ ?_⟩
  exact asymptotic_bound_of_galois_baseChange hF hex hEbar hf_pos hq₁_eq hcard_k₁
    L₁ F₁ hF₁_eq Lbar Fbar rfl rfl hLbar_le_Fbar hLbar hFbar xE xL rfl hxL_tr hLbar_gen
    hΦ_lift hm hrank_k' hcomp_F'

/-- Given an abstract finite Galois extension $E / K_0$ containing $F$ with $K_0 \subseteq k(x)$,
pass to the exact constant field $k_1$ of $E / k$ and apply `asymptotic_bound_of_galois_closure`.
Keeping $K_0$ and $E$ as opaque type parameters avoids `Subalgebra.instSMulSubtypeMem` diamonds. -/
private theorem asymptotic_bound_of_galois_over_adjoin {k : Type u} {K₀ F E : Type v}
    [Field k] [Finite k] [Field K₀] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra K₀ F] [Algebra K₀ E] [Algebra F E]
    [IsScalarTower k F E] [IsScalarTower K₀ F E]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F]
    {x : F} (hx_tr : Transcendental k x) (hK₀_le : ∀ z : K₀, algebraMap K₀ F z ∈ k⟮x⟯)
    [FiniteDimensional K₀ E] [FiniteDimensional F E] [IsGalois K₀ E] :
    ∃ (s m₀ : ℕ) (C : ℝ), 0 < s ∧ 0 ≤ C ∧
      ∀ m : ℕ, m₀ ≤ m →
        ∀ (k' : Type v) (F' : Type v) [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
          [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
          [FiniteDimensional k k'] [FiniteDimensional F F'],
          Module.finrank k k' = (2 * s) * m → (hcomp : constantCompositum F k' F' = ⊤) →
          |(rationalPlaceCard (hF.of_constantCompositum_eq_top hcomp) : ℝ) -
              ((Nat.card k : ℝ) ^ ((2 * s) * m) + 1)| ≤
            C * (Real.sqrt (Nat.card k)) ^ ((2 * s) * m) := by
  classical
  have hE : IsFunctionField k E := hF.finite_extension
  let k₁ : IntermediateField k E := _root_.algebraicClosure k E
  have _ : FiniteDimensional k k₁ := hE.finiteDimensional_algebraicClosure
  have _ : Finite k₁ := Module.finite_of_finite k
  have hE₁ : IsFunctionField k₁ E := hE.algebraicClosure
  have hexE₁ : IsIntegrallyClosedIn k₁ E := isIntegrallyClosedIn_algebraicClosure
  let _ : PerfectField k₁ := inferInstance
  set s : ℕ := Module.finrank k k₁
  have hs_pos : 0 < s := Module.finrank_pos
  have hcard_k₁ : Nat.card k₁ = (Nat.card k) ^ s := by
    rw [Module.natCard_eq_pow_finrank (K := k) (V := k₁)]
  obtain ⟨p, hp_char⟩ := CharP.exists k₁
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero k₁ p).resolve_right fun h0 ↦ by
    subst h0
    have _ : CharZero k₁ := CharP.charP_to_charZero k₁
    exact not_finite k₁
  have _ : Fact p.Prime := ⟨hp_prime⟩
  let _ : Fintype k₁ := Fintype.ofFinite k₁
  obtain ⟨⟨f_exp, hf_pos⟩, _, hq₁_pow⟩ := FiniteField.card k₁ p
  have hq₁_eq : Nat.card k₁ = p ^ f_exp := by
    rw [Nat.card_eq_fintype_card]; exact hq₁_pow
  let xE : E := algebraMap F E x
  have hxE_tr : Transcendental k₁ xE := by
    have htr_k : Transcendental k xE :=
      (transcendental_algebraMap_iff (algebraMap F E).injective).mpr hx_tr
    exact (Algebra.IsAlgebraic.transcendental_iff k k₁).mp htr_k
  let L₁ : IntermediateField k₁ E := IntermediateField.adjoin k₁ {xE}
  let F₁ : IntermediateField k₁ E := IntermediateField.adjoin k₁ (Set.range (algebraMap F E))
  have hL₁_le_F₁ : L₁ ≤ F₁ :=
    IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr ⟨x, rfl⟩)
  have hK₀_le_L₁ : ∀ z : K₀, algebraMap K₀ E z ∈ L₁ := by
    intro z
    have hzeq : algebraMap K₀ E z = algebraMap F E (algebraMap K₀ F z) :=
      IsScalarTower.algebraMap_apply K₀ F E z
    rw [hzeq]
    have hle : IntermediateField.adjoin k ({x} : Set F) ≤
        (L₁.restrictScalars k).comap (IsScalarTower.toAlgHom k F E) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact IntermediateField.subset_adjoin k₁ {xE} (Set.mem_singleton xE)
    exact hle (hK₀_le z)
  let _ : Algebra K₀ L₁ := ((algebraMap K₀ E).codRestrict L₁ hK₀_le_L₁).toAlgebra
  have _ : IsScalarTower K₀ L₁ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra L₁ F₁ := (IntermediateField.inclusion hL₁_le_F₁).toRingHom.toAlgebra
  have _ : IsScalarTower L₁ F₁ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional L₁ E := FiniteDimensional.right K₀ L₁ E
  have _ : IsGalois L₁ E := IsGalois.tower_top_of_isGalois K₀ L₁ E
  have _ : Algebra.IsGeometricallyReduced k₁ E := isGeometricallyReduced_of_separating hxE_tr
  exact asymptotic_bound_of_galois_closure hF hex hE₁ hexE₁ hf_pos hs_pos hq₁_eq hcard_k₁
    xE hxE_tr L₁ F₁ rfl rfl hL₁_le_F₁

/-- Given an abstract separating base field $K_0 \subseteq k(x)$ with $F / K_0$ finite separable,
form its normal closure $E = \mathrm{normalClosure}(K_0, F, \overline{F})$ and invoke
`asymptotic_bound_of_galois_over_adjoin`. -/
private theorem asymptotic_bound_of_normalClosure {k : Type u} {K₀ F : Type v}
    [Field k] [Finite k] [Field K₀] [Field F]
    [Algebra k K₀] [Algebra k F] [Algebra K₀ F] [IsScalarTower k K₀ F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F]
    [FiniteDimensional K₀ F] [Algebra.IsSeparable K₀ F]
    {x : F} (hx_tr : Transcendental k x)
    (hK₀_le : ∀ z : K₀, algebraMap K₀ F z ∈ k⟮x⟯) :
    ∃ (s m₀ : ℕ) (C : ℝ), 0 < s ∧ 0 ≤ C ∧
      ∀ m : ℕ, m₀ ≤ m →
        ∀ (k' : Type v) (F' : Type v) [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
          [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
          [FiniteDimensional k k'] [FiniteDimensional F F'],
          Module.finrank k k' = (2 * s) * m → (hcomp : constantCompositum F k' F' = ⊤) →
          |(rationalPlaceCard (hF.of_constantCompositum_eq_top hcomp) : ℝ) -
              ((Nat.card k : ℝ) ^ ((2 * s) * m) + 1)| ≤
            C * (Real.sqrt (Nat.card k)) ^ ((2 * s) * m) := by
  classical
  let Ω : Type v := AlgebraicClosure F
  have _ : Algebra.IsAlgebraic K₀ Ω := Algebra.IsAlgebraic.trans K₀ F Ω
  have _ : Normal K₀ Ω := ⟨fun _ ↦ IsAlgClosed.splits _⟩
  let E : IntermediateField K₀ Ω := IntermediateField.normalClosure K₀ F Ω
  have hF_le_E : ∀ y : F, algebraMap F Ω y ∈ E := fun y ↦
    (IsScalarTower.toAlgHom K₀ F Ω).fieldRange_le_normalClosure ⟨y, rfl⟩
  let _ : Algebra F E := ((algebraMap F Ω).codRestrict E hF_le_E).toAlgebra
  have _ : IsScalarTower k K₀ E := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap k Ω c = algebraMap K₀ Ω (algebraMap k K₀ c)
    exact IsScalarTower.algebraMap_apply k K₀ Ω c
  have _ : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap k Ω c = algebraMap F Ω (algebraMap k F c)
    exact IsScalarTower.algebraMap_apply k F Ω c
  have _ : IsScalarTower K₀ F E := IsScalarTower.of_algebraMap_eq fun z ↦ Subtype.ext <| by
    change algebraMap K₀ Ω z = algebraMap F Ω (algebraMap K₀ F z)
    exact IsScalarTower.algebraMap_apply K₀ F Ω z
  have _ : FiniteDimensional K₀ E := normalClosure.is_finiteDimensional K₀ F Ω
  have _ : IsGalois K₀ E := IsGalois.normalClosure_of_isSeparable K₀ F Ω
  have _ : FiniteDimensional F E := FiniteDimensional.right K₀ F E
  exact asymptotic_bound_of_galois_over_adjoin (K₀ := K₀) (E := E) hF hex hx_tr hK₀_le

/-- **Two-sided asymptotic point-count bound**: for any algebraic function field $F / k$ with
finite exact constant field $k$, there exist positive integers $s, m_0$ and $C \ge 0$ such that
every constant-field extension $F' = F \cdot k'$ with $[k' : k] = 2 s m$ ($m \ge m_0$) satisfies
$|N(F') - (q^{2 s m} + 1)| \le C (\sqrt{q})^{2 s m}$. -/
private theorem exists_asymptotic_rationalPlaceCount_bound {k : Type u} {F : Type v}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ (s m₀ : ℕ) (C : ℝ), 0 < s ∧ 0 ≤ C ∧
      ∀ m : ℕ, m₀ ≤ m →
        ∀ (k' : Type v) (F' : Type v) [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
          [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
          [FiniteDimensional k k'] [FiniteDimensional F F'],
          Module.finrank k k' = (2 * s) * m → (hcomp : constantCompositum F k' F' = ⊤) →
          |(rationalPlaceCard (hF.of_constantCompositum_eq_top hcomp) : ℝ) -
              ((Nat.card k : ℝ) ^ ((2 * s) * m) + 1)| ≤
            C * (Real.sqrt (Nat.card k)) ^ ((2 * s) * m) := by
  classical
  let _ : PerfectField k := inferInstance
  obtain ⟨x, hx_tr, hx_sep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ : Algebra.IsSeparable k⟮x⟯ F := hx_sep
  let _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx_tr
  have _ : Algebra.IsGeometricallyReduced k F := isGeometricallyReduced_of_separating hx_tr
  exact asymptotic_bound_of_normalClosure (K₀ := k⟮x⟯) hF hex hx_tr fun z ↦ z.property

end GaloisAsymptotic

/-! ### 3. The Hasse--Weil theorem -/

/-- **Hasse--Weil bound for algebraic function fields**: if $F / k$ is an algebraic function field
with finite exact constant field $k$ of cardinality $q$ and genus $g$, then its rational place
count $N(F)$ satisfies $|N(F) - (q + 1)| \le 2 g \sqrt{q}$. -/
theorem abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt {k : Type u} {F : Type v}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    |(rationalPlaceCard hF : ℝ) - ((Nat.card k : ℝ) + 1)| ≤
      2 * (genus k F : ℝ) * Real.sqrt (Nat.card k) := by
  obtain ⟨s, m₀, C, hs, hC, hasymp⟩ := exists_asymptotic_rationalPlaceCount_bound hF hex
  exact abs_rationalPlaceCount_sub_le_of_asymptotic hF hex (s := 2 * s) (m₀ := m₀)
    (by omega) hC hasymp

end TauCeti
