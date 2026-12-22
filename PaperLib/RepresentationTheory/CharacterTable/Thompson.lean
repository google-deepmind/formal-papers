module

public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.RepresentationTheory.CharacterTable.PGroupExtension

import PaperLib.GroupTheory.Finite.Carter
import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.RepresentationTheory.Character.Center
import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.CharacterTable.Degree.Basic
import TauCeti.RepresentationTheory.CharacterTable.Degree.Center
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Thompson's Character-Degree Normal $p$-Complement Theorem

This module proves John G. Thompson's 1970 character-degree criterion for normal $p$-complements in
finite groups, its normal-subgroup specialization, and domain-authentic witnesses on
$\mathrm{Sym}(3)$, all under standard Lean axioms:

1. **Thompson's character-degree normal $p$-complement theorem**: if $G$ is a finite group, $p$ is
   prime, and $p \mid \chi(1)$ for every nonlinear irreducible complex character $\chi$ of $G$,
   then $G$ is $p$-nilpotent (`Group.IsPNilpotent p G`).
2. **Normal-subgroup specialization**: if $N \trianglelefteq G$ is a normal subgroup of a finite
   group $G$ and $p \mid \chi(1)$ for every irreducible complex character $\chi$ of $G$ satisfying
   $N \not\le \ker(\chi)$, then $N$ is $p$-nilpotent.
3. **Domain-authentic witnesses on $\mathrm{Sym}(3)$**: positive non-abelian $2$-nilpotency witness
   at $p = 2$, and prime-sharpness counterexample at $p = 3$.

## Main declarations

* `Group.isPNilpotent_of_forall_irreducible_dvd_characterDegree`:
  Thompson's character-degree normal $p$-complement theorem.
* `Subgroup.isPNilpotent_of_forall_irreducible_not_le_ker_dvd_characterDegree`:
  normal-subgroup specialization of Thompson's theorem via $H = N P$ ($P \in \mathrm{Syl}_p(G)$).
* `Group.isPNilpotent_two_perm_fin_three_thompson_witness`,
  `Group.not_isPNilpotent_three_perm_fin_three_thompson_sharpness`:
  positive non-abelian witness and prime-sharpness counterexample on `Equiv.Perm (Fin 3)`.

## Source correspondence

* J. G. Thompson, *Normal $p$-complements and irreducible characters*, J. Algebra **14** (1970),
  129–134; I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea (1976), Cor. 12.2.

## References

* Antonio Beltrán, María José Felipe, Carmen Melchor, *An Arad and Fisman's theorem on products
  of conjugacy classes revisited*, arXiv:2410.02393 (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory
open scoped IsMulCommutative Pointwise

universe u v

/-! ### 1. Thompson's Character-Degree Normal $p$-Complement Theorem -/

section ThompsonTheorem

private lemma pow_card_eq_one_monoidHom {G M : Type*} [Group G] [CommGroup M]
    (χ : G →* M) : χ ^ Nat.card G = 1 :=
  MonoidHom.ext fun g ↦ by rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one]; rfl

private lemma orderOf_monoidHom_pos {G M : Type*} [Group G] [Finite G] [CommGroup M]
    (χ : G →* M) : 0 < orderOf χ :=
  (isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card G, Nat.card_pos,
    pow_card_eq_one_monoidHom χ⟩).orderOf_pos

private local instance instSimpleFDRepOfIrreducibleRepresentation {G : Type u} [Group G] [Finite G]
    (i : Fin (Nat.card (ConjClasses G))) :
    Simple (FDRep.of (TauCeti.irreducibleRepresentation ℂ i)) :=
  (FDRep.simple_iff_isIrreducible _).mpr (by rw [FDRep.of_ρ']; infer_instance)

private lemma finrank_eq_sum_finrank_hom_mul_characterDegree
    {G : Type u} [Group G] [Finite G] (W : FDRep ℂ G) :
    Module.finrank ℂ W =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        Module.finrank ℂ (W ⟶ FDRep.of (TauCeti.irreducibleRepresentation ℂ i)) *
          TauCeti.characterDegree ℂ i := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hexp := TauCeti.ClassFunction.apply_eq_sum_characterPairing_mul_character
    (TauCeti.irreducibleRepresentation ℂ)
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (Nat.card_fin _)
    (TauCeti.ClassFunction.ofFDRep W) 1
  have hlhs : (TauCeti.ClassFunction.ofFDRep W).val 1 = (Module.finrank ℂ W : ℂ) := by
    rw [TauCeti.ClassFunction.ofFDRep_apply, W.char_one]
  have hrhs (i : Fin (Nat.card (ConjClasses G))) :
      TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ i))
          (TauCeti.ClassFunction.ofFDRep W) *
        (TauCeti.irreducibleRepresentation ℂ i).character 1 =
      ((Module.finrank ℂ (W ⟶ FDRep.of (TauCeti.irreducibleRepresentation ℂ i)) *
        TauCeti.characterDegree ℂ i : ℕ) : ℂ) := by
    have hof : TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ i) =
        TauCeti.ClassFunction.ofFDRep (FDRep.of (TauCeti.irreducibleRepresentation ℂ i)) := by
      rw [TauCeti.ClassFunction.ofFDRep_eq_ofCharacter, FDRep.of_ρ']
    rw [hof, TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
      TauCeti.character_irreducibleRepresentation, TauCeti.irreducibleCharacter_one, Nat.cast_mul]
  rw [hlhs] at hexp; simp_rw [hrhs] at hexp; rw [← Nat.cast_sum] at hexp
  exact Nat.cast_injective hexp

private lemma injective_of_simple_hom_ne_zero {k : Type*} {G : Type u} [Field k] [Group G]
    {U X : FDRep k G} [Simple U] {ψ : U ⟶ X} (hψ : ψ ≠ 0) :
    Function.Injective ψ.hom.hom.hom := by
  let f : U →ₗ[k] X := ψ.hom.hom.hom
  have hf_ne : f ≠ 0 := fun hf0 ↦ hψ (Action.Hom.ext (FGModuleCat.hom_ext hf0))
  let K_sub : Subrepresentation U.ρ :=
    { toSubmodule := LinearMap.ker f
      apply_mem_toSubmodule := fun g {u} hu ↦ by
        rw [LinearMap.mem_ker] at hu ⊢
        have hcomm : f (U.ρ g u) = X.ρ g (f u) := by
          simpa [f] using LinearMap.congr_fun (FDRep.hom_hom_hom_comm ψ g) u
        rw [hcomm, hu, map_zero] }
  rcases (FDRep.isIrreducible_of_simple U).eq_bot_or_eq_top K_sub with hbot | htop
  · exact LinearMap.ker_eq_bot.mp (congrArg Subrepresentation.toSubmodule hbot)
  · refine False.elim (hf_ne (LinearMap.ext fun u ↦ ?_))
    have hu : u ∈ K_sub.toSubmodule := by
      rw [htop, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
    exact hu

private lemma characterDegree_eq_finrank_of_simple {G : Type u} [Group G] [Finite G]
    (V : FDRep ℂ G) [Simple V] :
    ∃ i : Fin (Nat.card (ConjClasses G)),
      TauCeti.irreducibleCharacter ℂ i = V.character ∧
        TauCeti.characterDegree ℂ i = Module.finrank ℂ V := by
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ
    (FDRep.character_mem_irreducibleCharacters V)
  refine ⟨i, hi, Nat.cast_injective (R := ℂ) ?_⟩
  rw [← TauCeti.irreducibleCharacter_one, hi, V.char_one]

private lemma coe_detChar_eq_character_of_finrank_eq_one {G : Type u} {V : Type v} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hdim : Module.finrank ℂ V = 1) (g : G) :
    (ρ.detChar g : ℂ) = ρ.character g := by
  let b : Module.Basis (Fin 1) ℂ V := Module.finBasisOfFinrankEq ℂ V hdim
  rw [Representation.coe_detChar_apply, ← LinearMap.det_toMatrix b (ρ g), Matrix.det_fin_one,
    Representation.character, LinearMap.trace_eq_matrix_trace ℂ b (ρ g), Matrix.trace_fin_one]

private lemma not_dvd_orderOf_detChar_of_inertia_eq_top_piResidual
    {p : ℕ} (hp : p.Prime) {G : Type u} [Group G] [Finite G]
    {i : Fin (Nat.card (ConjClasses (Subgroup.piResidual ({p} : Set ℕ) G)))}
    (hI : TauCeti.inertia
      (FDRep.of (TauCeti.irreducibleRepresentation ℂ i) :
        FDRep ℂ (Subgroup.piResidual ({p} : Set ℕ) G)) = ⊤) :
    ¬ p ∣ orderOf (FDRep.of (TauCeti.irreducibleRepresentation ℂ i)).detChar := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  let L : Subgroup G := Subgroup.piResidual ({p} : Set ℕ) G
  let U : FDRep ℂ L := FDRep.of (TauCeti.irreducibleRepresentation ℂ i)
  have hm_pos : 0 < orderOf U.detChar := orderOf_monoidHom_pos U.detChar
  obtain ⟨q, hmq⟩ := hdvd
  change orderOf U.detChar = p * q at hmq
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · rw [mul_zero] at hmq; exact (hm_pos.ne' hmq).elim
    · exact hpos
  let φ : L →* ℂˣ := U.detChar ^ q
  have hφ_pow : φ ^ p = 1 := by
    change (U.detChar ^ q) ^ p = 1; rw [← pow_mul, mul_comm, ← hmq, pow_orderOf_eq_one]
  have hφ_ne : φ ≠ 1 := fun h1 ↦
    not_lt_of_ge (orderOf_le_of_pow_eq_one hq_pos h1)
      (hmq.symm ▸ lt_mul_of_one_lt_left hq_pos hp.one_lt)
  have hex : ∃ x₀ : L, φ x₀ ≠ 1 := by by_contra! hall; exact hφ_ne (MonoidHom.ext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  have : Finite φ.range := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  let z₀ : φ.range := ⟨φ x₀, x₀, rfl⟩
  have hz₀_ne : z₀ ≠ 1 := fun h ↦ hx₀ (congrArg Subtype.val h)
  have hz₀_pow : z₀ ^ p = 1 := Subtype.ext (by simpa using DFunLike.congr_fun hφ_pow x₀)
  have hz₀_ord : orderOf z₀ = p :=
    (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hz₀_pow) |>.resolve_left
      (orderOf_eq_one_iff.not.mpr hz₀_ne)
  have hp_dvd_range : p ∣ Nat.card φ.range := hz₀_ord ▸ orderOf_dvd_natCard z₀
  have : NeZero p := ⟨hp.ne_zero⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hrange_pow (z : φ.range) : ((z.val : ℂˣ) : ℂ) ^ p = 1 := by
    obtain ⟨x, hx⟩ := z.property
    have hxp : φ x ^ p = 1 := by
      simpa [MonoidHom.pow_apply] using DFunLike.congr_fun hφ_pow x
    rw [← hx, ← Units.val_pow_eq_pow_val, hxp, Units.val_one]
  let idxFun : φ.range → Fin p := fun z ↦
    ⟨Classical.choose (hζ.eq_pow_of_pow_eq_one (hrange_pow z)),
      (Classical.choose_spec (hζ.eq_pow_of_pow_eq_one (hrange_pow z))).1⟩
  have hidx_inj : Function.Injective idxFun := fun z₁ z₂ heq ↦ by
    have hk : (idxFun z₁).val = (idxFun z₂).val := congrArg Fin.val heq
    have h₁ := (Classical.choose_spec (hζ.eq_pow_of_pow_eq_one (hrange_pow z₁))).2
    have h₂ := (Classical.choose_spec (hζ.eq_pow_of_pow_eq_one (hrange_pow z₂))).2
    exact Subtype.ext (Units.ext (h₁.symm.trans ((congrArg (ζ ^ ·) hk).trans h₂)))
  have hrange_le : Nat.card φ.range ≤ p := by
    simpa using Nat.card_le_card_of_injective idxFun hidx_inj
  have hker_idx : φ.ker.index = p := by
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
    exact le_antisymm hrange_le (Nat.le_of_dvd Nat.card_pos hp_dvd_range)
  let K₀ : Subgroup G := φ.ker.map L.subtype
  have hK₀L : K₀ ≤ L := Subgroup.map_subtype_le φ.ker
  have hK₀_norm : K₀.Normal :=
      { conj_mem := by
          rintro _ ⟨x, hx, rfl⟩ g
          have hgI : g⁻¹ ∈ TauCeti.inertia U := hI ▸ Subgroup.mem_top g⁻¹
          obtain ⟨e⟩ := TauCeti.mem_inertia_iff.mp hgI
          let x' : L := ⟨g * (x : G) * g⁻¹, Subgroup.Normal.conj_mem (x : G) x.property g⟩
          have hU_det : U.detChar x' = U.detChar x := by
            have heval := DFunLike.congr_fun (FDRep.detChar_eq_of_iso e) x
            have hconj_x : MulAut.conjNormal (g⁻¹)⁻¹ x = x' := Subtype.ext (by simp [x'])
            have hdet_conj : (TauCeti.conjNormalFDRep g⁻¹ U).detChar x = U.detChar x' :=
              Units.ext (by
                simp only [FDRep.detChar_def, Representation.coe_detChar_apply,
                  TauCeti.conjNormalFDRep_ρ, hconj_x]; rfl)
            exact hdet_conj.symm.trans heval
          have hφ_x' : φ x' = 1 := by
            change U.detChar x' ^ q = 1; rw [hU_det]; exact MonoidHom.mem_ker.mp hx
          exact ⟨x', MonoidHom.mem_ker.mpr hφ_x', rfl⟩ }
  have hrel : K₀.relIndex L = p := by
    change (K₀.subgroupOf L).index = p
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective L.subtype_injective]
    exact hker_idx
  have hGL_p : IsPGroup p (G ⧸ L) :=
    isPiGroup_singleton_iff_isPGroup.mp (Subgroup.isPiGroup_quotient_piResidual ({p} : Set ℕ) G)
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hGL_p
  have hK₀_card : Nat.card (G ⧸ K₀) = p ^ (a + 1) := by
    rw [← Subgroup.index_eq_card K₀, ← Subgroup.relIndex_mul_index hK₀L, hrel,
      Subgroup.index_eq_card L, ha, pow_succ']
  have hL_le : L ≤ K₀ := Subgroup.piResidual_le_iff_isPiGroup_quotient.mpr
    (isPiGroup_singleton_iff_isPGroup.mpr (IsPGroup.iff_card.mpr ⟨a + 1, hK₀_card⟩))
  have hp1 : p = 1 := by
    rw [← hrel]; change (K₀.subgroupOf L).index = 1
    rw [Subgroup.subgroupOf_eq_top.mpr hL_le, Subgroup.index_top]
  exact hp.ne_one hp1

private lemma simple_conjNormalFDRep_irreducible {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (g : G) (i : Fin (Nat.card (ConjClasses N))) :
    Simple (TauCeti.conjNormalFDRep g
      (FDRep.of (TauCeti.irreducibleRepresentation ℂ i) : FDRep ℂ N)) := by
  rw [FDRep.simple_iff_isIrreducible]
  exact (MonoidHom.isIrreducible_comp_surjective_iff (MulAut.conjNormal g⁻¹).toMonoidHom
    (MulAut.conjNormal g⁻¹).surjective (TauCeti.irreducibleRepresentation ℂ i)).mpr inferInstance

private noncomputable def conjRow {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (g : G) (i : Fin (Nat.card (ConjClasses N))) :
    Fin (Nat.card (ConjClasses N)) :=
  have := simple_conjNormalFDRep_irreducible N g i
  (TauCeti.finEquivIrreducibleCharacters ℂ N).symm
    ⟨(TauCeti.conjNormalFDRep g
        (FDRep.of (TauCeti.irreducibleRepresentation ℂ i) : FDRep ℂ N)).character,
      FDRep.character_mem_irreducibleCharacters _⟩

private lemma irreducibleCharacter_conjRow {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (g : G) (i : Fin (Nat.card (ConjClasses N))) (x : N) :
    TauCeti.irreducibleCharacter ℂ (conjRow N g i) x =
      TauCeti.irreducibleCharacter ℂ i (MulAut.conjNormal g⁻¹ x) := by
  have := simple_conjNormalFDRep_irreducible N g i
  let cSub : TauCeti.irreducibleCharacters ℂ N :=
    ⟨(TauCeti.conjNormalFDRep g
        (FDRep.of (TauCeti.irreducibleRepresentation ℂ i) : FDRep ℂ N)).character,
      FDRep.character_mem_irreducibleCharacters _⟩
  have hfun : TauCeti.irreducibleCharacter ℂ (conjRow N g i) = cSub.val := by
    rw [← TauCeti.coe_finEquivIrreducibleCharacters_apply]
    exact congrArg Subtype.val ((TauCeti.finEquivIrreducibleCharacters ℂ N).apply_symm_apply cSub)
  rw [congrFun hfun x]
  change (TauCeti.conjNormalFDRep g
    (FDRep.of (TauCeti.irreducibleRepresentation ℂ i) : FDRep ℂ N)).character x = _
  rw [TauCeti.char_conjNormalFDRep]
  exact congrFun (TauCeti.character_irreducibleRepresentation ℂ i) (MulAut.conjNormal g⁻¹ x)

private lemma characterDegree_conjRow {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (g : G) (i : Fin (Nat.card (ConjClasses N))) :
    TauCeti.characterDegree ℂ (conjRow N g i) = TauCeti.characterDegree ℂ i := by
  apply Nat.cast_injective (R := ℂ)
  rw [← TauCeti.irreducibleCharacter_one, irreducibleCharacter_conjRow, map_one,
    TauCeti.irreducibleCharacter_one]

private lemma conjRow_eq_iff_mem_inertia {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (g : G) (i : Fin (Nat.card (ConjClasses N))) :
    conjRow N g i = i ↔
      g ∈ TauCeti.inertia (FDRep.of (TauCeti.irreducibleRepresentation ℂ i) : FDRep ℂ N) := by
  let U : FDRep ℂ N := FDRep.of (TauCeti.irreducibleRepresentation ℂ i)
  constructor
  · intro heq
    let _ : Fintype N := Fintype.ofFinite N
    let _ : Invertible (Nat.card N : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have hcf : TauCeti.ClassFunction.ofCharacter (TauCeti.conjNormalFDRep g U).ρ =
        TauCeti.ClassFunction.ofCharacter U.ρ := by
      ext x
      rw [TauCeti.ClassFunction.ofCharacter_apply, TauCeti.ClassFunction.ofCharacter_apply]
      change (TauCeti.conjNormalFDRep g U).character x = U.character x
      rw [TauCeti.char_conjNormalFDRep]
      change (TauCeti.irreducibleRepresentation ℂ i).character (MulAut.conjNormal g⁻¹ x) =
        (TauCeti.irreducibleRepresentation ℂ i).character x
      rw [TauCeti.character_irreducibleRepresentation]
      have h1 := irreducibleCharacter_conjRow N g i x; rw [heq] at h1; exact h1.symm
    have hpair :
        TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.ofCharacter (TauCeti.conjNormalFDRep g U).ρ)
          (TauCeti.ClassFunction.ofCharacter U.ρ) = 1 := by
      rw [hcf, show U.ρ = TauCeti.irreducibleRepresentation ℂ i from FDRep.of_ρ' _]
      exact TauCeti.ClassFunction.characterPairing_ofCharacter_self
        (TauCeti.irreducibleRepresentation ℂ i)
    rw [TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank] at hpair
    have h1 :
        Module.finrank ℂ
          (Representation.IntertwiningMap U.ρ (TauCeti.conjNormalFDRep g U).ρ) = 1 :=
      Nat.cast_injective (R := ℂ) (by simpa using hpair)
    have : Nontrivial (Representation.IntertwiningMap U.ρ (TauCeti.conjNormalFDRep g U).ρ) :=
      Module.nontrivial_of_finrank_pos (h1.symm ▸ zero_lt_one)
    obtain ⟨q, hq⟩ := exists_ne (0 : Representation.IntertwiningMap U.ρ
      (TauCeti.conjNormalFDRep g U).ρ)
    exact Representation.IntertwiningMap.mem_inertia q hq
  · intro hg
    apply TauCeti.irreducibleCharacter_injective ℂ; ext x
    rw [irreducibleCharacter_conjRow, ← TauCeti.character_irreducibleRepresentation]
    have hsub : MulAut.conjNormal g⁻¹ x =
        ⟨g⁻¹ * (x : G) * g, Subgroup.Normal.conj_mem' inferInstance (x : G) x.property g⟩ :=
      Subtype.ext (by simp)
    rw [hsub]; exact TauCeti.char_conj_eq_of_mem_inertia (A := U) hg x

private lemma card_modEq_invariant_linear_rows {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [Finite G] (L : Subgroup G) [L.Normal] (hGL_p : IsPGroup p (G ⧸ L))
    (hinv_deg : ∀ i : Fin (Nat.card (ConjClasses L)),
      TauCeti.inertia (FDRep.of (TauCeti.irreducibleRepresentation ℂ i) : FDRep ℂ L) = ⊤ →
      ¬ p ∣ TauCeti.characterDegree ℂ i → TauCeti.characterDegree ℂ i = 1) :
    ∃ (S_one : Finset (Fin (Nat.card (ConjClasses L)))),
      (∀ i, i ∈ S_one ↔
        TauCeti.inertia (FDRep.of (TauCeti.irreducibleRepresentation ℂ i) : FDRep ℂ L) = ⊤ ∧
          TauCeti.characterDegree ℂ i = 1) ∧
      Nat.card L ≡ S_one.card [MOD p] := by
  classical
  let I := Fin (Nat.card (ConjClasses L))
  have hconj_one (i : I) : conjRow L 1 i = i := (conjRow_eq_iff_mem_inertia L 1 i).mpr (one_mem _)
  have hconj_mul (g₁ g₂ : G) (i : I) : conjRow L (g₁ * g₂) i = conjRow L g₁ (conjRow L g₂ i) := by
    apply TauCeti.irreducibleCharacter_injective ℂ; ext x
    rw [irreducibleCharacter_conjRow, irreducibleCharacter_conjRow, irreducibleCharacter_conjRow]
    have hm : MulAut.conjNormal (g₁ * g₂)⁻¹ x =
        MulAut.conjNormal g₂⁻¹ (MulAut.conjNormal g₁⁻¹ x) := by ext; simp [mul_assoc]
    rw [hm]
  have hconj_mem {n : G} (hn : n ∈ L) (i : I) : conjRow L n i = i :=
    (conjRow_eq_iff_mem_inertia L n i).mpr (TauCeti.le_inertia _ hn)
  let actI : MulAction (G ⧸ L) I :=
    { smul := Quotient.lift (fun g i ↦ conjRow L g i) fun g₁ g₂ hrel ↦ funext fun i ↦ by
        have hg₂ : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        conv_rhs => rw [hg₂, hconj_mul, hconj_mem (QuotientGroup.leftRel_apply.mp hrel)]
      one_smul := hconj_one
      mul_smul := fun q₁ q₂ i ↦ by
        obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective L q₁
        obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective L q₂
        exact hconj_mul g₁ g₂ i }
  have hdeg_smul (q : G ⧸ L) (i : I) :
      TauCeti.characterDegree ℂ (actI.smul q i) = TauCeti.characterDegree ℂ i := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective L q; exact characterDegree_conjRow L g i
  let α := {x : I × Fin (Nat.card L) // x.2.val < TauCeti.characterDegree ℂ x.1 ^ 2}
  let _ : MulAction (G ⧸ L) α :=
    { smul q s := ⟨(actI.smul q s.val.1, s.val.2), by rw [hdeg_smul]; exact s.property⟩
      one_smul s := Subtype.ext (Prod.ext (actI.one_smul s.val.1) rfl)
      mul_smul q₁ q₂ s := Subtype.ext (Prod.ext (actI.mul_smul q₁ q₂ s.val.1) rfl) }
  have hdeg_le_card (i : I) : TauCeti.characterDegree ℂ i ^ 2 ≤ Nat.card L :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      (TauCeti.sum_characterDegree_sq_eq_card (k := ℂ) (G := L))
  let eα : α ≃ Σ i : I, Fin (TauCeti.characterDegree ℂ i ^ 2) :=
    { toFun s := ⟨s.val.1, ⟨s.val.2.val, s.property⟩⟩
      invFun y := ⟨(y.1, ⟨y.2.val, lt_of_lt_of_le y.2.isLt (hdeg_le_card y.1)⟩), y.2.isLt⟩
      left_inv _ := Subtype.ext (Prod.ext rfl (Fin.ext rfl))
      right_inv _ := rfl }
  have hcard_α : Nat.card α = Nat.card L := by
    rw [Nat.card_congr eα, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simpa using TauCeti.sum_characterDegree_sq_eq_card (k := ℂ) (G := L)
  have hfix_iff (s : α) :
      s ∈ MulAction.fixedPoints (G ⧸ L) α ↔
        TauCeti.inertia (FDRep.of (TauCeti.irreducibleRepresentation ℂ s.val.1) : FDRep ℂ L) =
            ⊤ := by
    rw [MulAction.mem_fixedPoints, eq_top_iff]
    refine ⟨fun hs g _ ↦ (conjRow_eq_iff_mem_inertia L g s.val.1).mp
      (congrArg (fun z : α ↦ z.val.1) (hs (QuotientGroup.mk' L g))), fun htop q ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective L q
    exact Subtype.ext (Prod.ext
      ((conjRow_eq_iff_mem_inertia L g s.val.1).mpr (htop (Subgroup.mem_top g))) rfl)
  let S_inv : Finset I := Finset.univ.filter fun i ↦
    TauCeti.inertia (FDRep.of (TauCeti.irreducibleRepresentation ℂ i) : FDRep ℂ L) = ⊤
  let S_one : Finset I := S_inv.filter fun i ↦ TauCeti.characterDegree ℂ i = 1
  have hcard_fix : Nat.card (MulAction.fixedPoints (G ⧸ L) α) =
      ∑ i ∈ S_inv, TauCeti.characterDegree ℂ i ^ 2 := by
    rw [Nat.card_eq_fintype_card]
    let eFix : MulAction.fixedPoints (G ⧸ L) α ≃
        Σ i : {i : I // i ∈ S_inv}, Fin (TauCeti.characterDegree ℂ i.val ^ 2) :=
      { toFun x := ⟨⟨x.val.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hfix_iff x.val).mp x.property⟩⟩,
          ⟨x.val.val.2.val, x.val.property⟩⟩
        invFun y :=
          ⟨⟨(y.1.val, ⟨y.2.val, lt_of_lt_of_le y.2.isLt (hdeg_le_card y.1.val)⟩), y.2.isLt⟩,
            (hfix_iff _).mpr (Finset.mem_filter.mp y.1.property).2⟩
        left_inv _ := Subtype.ext (Subtype.ext (Prod.ext rfl (Fin.ext rfl)))
        right_inv _ := rfl }
    rw [Fintype.card_congr eFix, Fintype.card_sigma]; simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort S_inv (fun i ↦ TauCeti.characterDegree ℂ i ^ 2)
  have hmod₁ : Nat.card L ≡ ∑ i ∈ S_inv, TauCeti.characterDegree ℂ i ^ 2 [MOD p] := by
    have hfp : Nat.card α % p = Nat.card (MulAction.fixedPoints (G ⧸ L) α) % p :=
      hGL_p.card_modEq_card_fixedPoints α
    rwa [hcard_α, hcard_fix] at hfp
  have hmod₂ : (∑ i ∈ S_inv, TauCeti.characterDegree ℂ i ^ 2) ≡ S_one.card [MOD p] := by
    rw [← Finset.sum_filter_add_sum_filter_not S_inv (fun i ↦ TauCeti.characterDegree ℂ i = 1)]
    have hsum1 : ∑ i ∈ S_one, TauCeti.characterDegree ℂ i ^ 2 = S_one.card :=
      (Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, one_pow]).trans
        (by simp)
    have hdvd_rest : p ∣ ∑ i ∈ S_inv.filter (fun i ↦ ¬ TauCeti.characterDegree ℂ i = 1),
        TauCeti.characterDegree ℂ i ^ 2 := Finset.dvd_sum fun i hi ↦ by
      obtain ⟨hi_inv, hi_ne1⟩ := Finset.mem_filter.mp hi
      refine dvd_pow ?_ two_ne_zero; by_contra hndvd
      exact hi_ne1 (hinv_deg i (Finset.mem_filter.mp hi_inv).2 hndvd)
    rw [hsum1]; obtain ⟨t, ht⟩ := hdvd_rest; rw [ht, Nat.ModEq]; simp [Nat.add_mul_mod_self_left]
  exact ⟨S_one, fun i ↦ by simp [S_one, S_inv], hmod₁.trans hmod₂⟩

private lemma dvd_characterDegree_of_pprime_index_intertwiner
    {p : ℕ} (hp : p.Prime) {G : Type u} [Group G] [Finite G] {K : Subgroup G}
    (hK_idx : ¬ p ∣ K.index) (j : Fin (Nat.card (ConjClasses K)))
    (hdvd_constituent : ∀ (i : Fin (Nat.card (ConjClasses G)))
      (ψ : (FDRep.of (TauCeti.irreducibleRepresentation ℂ j) : FDRep ℂ K) ⟶
        K.resFDRep (FDRep.of (TauCeti.irreducibleRepresentation ℂ i))),
      Function.Injective ψ.hom.hom.hom → p ∣ TauCeti.characterDegree ℂ i) :
    p ∣ TauCeti.characterDegree ℂ j := by
  let U : FDRep ℂ K := FDRep.of (TauCeti.irreducibleRepresentation ℂ j)
  let W : FDRep ℂ G := TauCeti.indFDRep U
  have hU_dim : Module.finrank ℂ U = TauCeti.characterDegree ℂ j := Module.finrank_fin_fun ℂ
  have hsum := finrank_eq_sum_finrank_hom_mul_characterDegree W
  rw [TauCeti.finrank_indFDRep, hU_dim] at hsum
  have hdvd_prod : p ∣ K.index * TauCeti.characterDegree ℂ j := by
    rw [hsum]; refine Finset.dvd_sum fun i _ ↦ ?_
    let V_i : FDRep ℂ G := FDRep.of (TauCeti.irreducibleRepresentation ℂ i)
    by_cases hm : Module.finrank ℂ (W ⟶ V_i) = 0
    · rw [hm, zero_mul]; exact dvd_zero p
    · have hrec : Module.finrank ℂ (U ⟶ K.resFDRep V_i) ≠ 0 := by
        rwa [← FDRep.finrank_hom_indFDRep]
      have : Nontrivial (U ⟶ K.resFDRep V_i) :=
        Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hrec)
      obtain ⟨ψ, hψ⟩ := exists_ne (0 : U ⟶ K.resFDRep V_i)
      exact dvd_mul_of_dvd_right (hdvd_constituent i ψ (injective_of_simple_hom_ne_zero hψ)) _
  exact (hp.dvd_mul.mp hdvd_prod).resolve_left hK_idx

/-- **Thompson's Character-Degree Normal $p$-Complement Theorem (1970).** Let `G` be a finite
group and `p` a prime. If `p` divides `TauCeti.characterDegree ℂ i` for every nonlinear complex
irreducible character (`1 < TauCeti.characterDegree ℂ i`), then `G` is `p`-nilpotent
(`Group.IsPNilpotent p G`, equivalently `G` possesses a normal `p`-complement). -/
theorem Group.isPNilpotent_of_forall_irreducible_dvd_characterDegree
    {p : ℕ} {G : Type u} [Group G] [Finite G] (hp : p.Prime)
    (hdeg : ∀ i : Fin (Nat.card (ConjClasses G)),
      1 < TauCeti.characterDegree ℂ i → p ∣ TauCeti.characterDegree ℂ i) :
    Group.IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  suffices hmain :
      ∀ (n : ℕ) {H : Type u} [Group H] [Finite H], Nat.card H = n →
        (∀ i : Fin (Nat.card (ConjClasses H)),
          1 < TauCeti.characterDegree ℂ i → p ∣ TauCeti.characterDegree ℂ i) →
        Group.IsPNilpotent p H from hmain (Nat.card G) rfl hdeg
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hn hdeg; by_contra hnot
    -- Step T2: Every proper subgroup `K < ⊤` with `¬ p ∣ K.index` is `p`-nilpotent.
    have hT2 {K : Subgroup G} (hK_lt : K < ⊤) (hK_idx : ¬ p ∣ K.index) :
        Group.IsPNilpotent p K := by
      have hcard_lt : Nat.card K < n :=
        hn ▸ (Subgroup.card_lt_of_lt hK_lt).trans_eq Subgroup.card_top
      refine ih (Nat.card K) hcard_lt rfl fun j hj ↦
        dvd_characterDegree_of_pprime_index_intertwiner hp hK_idx j fun i ψ hinj ↦ ?_
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      have hU_dim : Module.finrank ℂ (FDRep.of (TauCeti.irreducibleRepresentation ℂ j) : FDRep ℂ K)
          = TauCeti.characterDegree ℂ j := Module.finrank_fin_fun ℂ
      have hVi_dim : Module.finrank ℂ
          (K.resFDRep (FDRep.of (TauCeti.irreducibleRepresentation ℂ i))) =
          TauCeti.characterDegree ℂ i := Module.finrank_fin_fun ℂ
      rw [hU_dim, hVi_dim] at hle; exact hdeg i (lt_of_lt_of_le hj hle)
    -- Step T3: Every proper quotient `G ⧸ M` (`M ≠ ⊥`) is `p`-nilpotent.
    have hT3 (M : Subgroup G) [M.Normal] (hM_ne : M ≠ ⊥) : Group.IsPNilpotent p (G ⧸ M) := by
      have hcardM_gt : 1 < Nat.card M := by
        by_contra! hle1
        exact hM_ne (Subgroup.eq_bot_of_card_eq M (le_antisymm hle1 Nat.card_pos))
      have hcardQ_lt : Nat.card (G ⧸ M) < n := by
        rw [← hn, ← Subgroup.card_mul_index M, Subgroup.index_eq_card M]
        exact lt_mul_of_one_lt_left Nat.card_pos hcardM_gt
      refine ih (Nat.card (G ⧸ M)) hcardQ_lt rfl fun j hj ↦ ?_
      let U : FDRep ℂ (G ⧸ M) := FDRep.of (TauCeti.irreducibleRepresentation ℂ j)
      let V : FDRep ℂ G := TauCeti.inflFDRep M U
      have : Simple V := (TauCeti.simple_inflFDRep_iff M U).mpr inferInstance
      obtain ⟨i, -, hi_deg⟩ := characterDegree_eq_finrank_of_simple V
      have hdeg_eq : TauCeti.characterDegree ℂ i = TauCeti.characterDegree ℂ j :=
        hi_deg.trans (Module.finrank_fin_fun ℂ)
      exact hdeg_eq ▸ hdeg i (hdeg_eq.symm ▸ hj)
    -- Step T4: `O_{p'}(G) = ⊥`.
    have hT4 : Subgroup.piCore ({p}ᶜ : Set ℕ) G = ⊥ := by
      by_contra hO_ne
      let O := Subgroup.piCore ({p}ᶜ : Set ℕ) G
      have hQ_pnil := Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp (hT3 O hO_ne)
      have hGO_p : IsPGroup p (G ⧸ O) :=
        (hQ_pnil.of_equiv (QuotientGroup.quotientMulEquivOfEq
          (Subgroup.piCore_quotient_piCore_eq_bot ({p}ᶜ : Set ℕ) G))).of_equiv
          QuotientGroup.quotientBot
      exact hnot (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr hGO_p)
    -- Step T5: Study `L := O^p(G)`.
    let L : Subgroup G := Subgroup.piResidual ({p} : Set ℕ) G
    have hGL_p : IsPGroup p (G ⧸ L) :=
      isPiGroup_singleton_iff_isPGroup.mp (Subgroup.isPiGroup_quotient_piResidual ({p} : Set ℕ) G)
    have hinv_deg (i : Fin (Nat.card (ConjClasses L)))
        (hI : TauCeti.inertia (FDRep.of (TauCeti.irreducibleRepresentation ℂ i) : FDRep ℂ L) = ⊤)
        (hndvd : ¬ p ∣ TauCeti.characterDegree ℂ i) : TauCeti.characterDegree ℂ i = 1 := by
      let U_i : FDRep ℂ L := FDRep.of (TauCeti.irreducibleRepresentation ℂ i)
      have hUi_dim : Module.finrank ℂ U_i = TauCeti.characterDegree ℂ i := Module.finrank_fin_fun ℂ
      obtain ⟨V, hV_simp, ⟨i_res⟩, -⟩ :=
        FDRep.exists_simple_extension_of_isPGroup_quotient hp hGL_p U_i hI
          (hUi_dim.symm ▸ hndvd) (not_dvd_orderOf_detChar_of_inertia_eq_top_piResidual hp hI)
      have hdim_V : Module.finrank ℂ V = TauCeti.characterDegree ℂ i :=
        (FDRep.isoToLinearEquiv i_res).finrank_eq.trans hUi_dim
      obtain ⟨r, -, hr_deg⟩ := characterDegree_eq_finrank_of_simple V
      rw [hdim_V] at hr_deg; by_contra hne1
      exact hndvd (hr_deg ▸ hdeg r (hr_deg.symm ▸
        lt_of_le_of_ne (TauCeti.characterDegree_pos ℂ i) (Ne.symm hne1)))
    obtain ⟨S_one, hS_one_mem, hmod_L⟩ := card_modEq_invariant_linear_rows L hGL_p hinv_deg
    obtain ⟨i_triv, hi_triv⟩ := TauCeti.exists_irreducibleCharacter_eq_one ℂ L
    have hi_triv_deg : TauCeti.characterDegree ℂ i_triv = 1 := Nat.cast_injective (R := ℂ)
      (by rw [← TauCeti.irreducibleCharacter_one, hi_triv, Nat.cast_one])
    have hi_triv_I : TauCeti.inertia
        (FDRep.of (TauCeti.irreducibleRepresentation ℂ i_triv) : FDRep ℂ L) = ⊤ := by
      rw [eq_top_iff]; intro g _
      refine (conjRow_eq_iff_mem_inertia L g i_triv).mp
        (TauCeti.irreducibleCharacter_injective ℂ ?_)
      ext x; rw [irreducibleCharacter_conjRow, hi_triv]
    have hi_triv_mem : i_triv ∈ S_one := (hS_one_mem i_triv).mpr ⟨hi_triv_I, hi_triv_deg⟩
    have hcard_ge_two : 2 ≤ S_one.card := by
      by_contra! hlt2
      have hpos_S : 0 < S_one.card := Finset.card_pos.mpr ⟨i_triv, hi_triv_mem⟩
      have hcard_eq1 : S_one.card = 1 := by omega
      rw [hcard_eq1] at hmod_L
      have hndvd_L : ¬ p ∣ Nat.card L := fun hdvd ↦
        hp.ne_one (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp
          ((Nat.modEq_zero_iff_dvd.mpr hdvd).symm.trans hmod_L).symm))
      have hL_pi : IsPiGroup ({p}ᶜ : Set ℕ) L := isPiGroup_iff_prime_dvd_card.mpr
        fun q _ hqdvd hqp ↦ hndvd_L ((Set.mem_singleton_iff.mp hqp) ▸ hqdvd)
      have hL_bot : L = ⊥ := le_bot_iff.mp (hT4 ▸ Subgroup.le_piCore_of_isPiGroup hL_pi)
      have hG_p : IsPGroup p G :=
        (hGL_p.of_equiv (QuotientGroup.quotientMulEquivOfEq hL_bot)).of_equiv
          QuotientGroup.quotientBot
      exact hnot hG_p.isPNilpotent
    obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ :=
      Finset.exists_mem_ne (lt_of_lt_of_le one_lt_two hcard_ge_two) i_triv
    obtain ⟨hi₀_I, hi₀_deg⟩ := (hS_one_mem i₀).mp hi₀_mem
    let U₀ : FDRep ℂ L := FDRep.of (TauCeti.irreducibleRepresentation ℂ i₀)
    have hU₀_dim : Module.finrank ℂ U₀ = 1 := (Module.finrank_fin_fun ℂ).trans hi₀_deg
    have hU₀_det_ne1 : U₀.detChar ≠ 1 := fun h1 ↦ hi₀_ne <| by
      apply TauCeti.irreducibleCharacter_injective ℂ; ext x
      rw [← TauCeti.character_irreducibleRepresentation,
        ← coe_detChar_eq_character_of_finrank_eq_one _ hU₀_dim x]
      have hx1 : U₀.detChar x = 1 := DFunLike.congr_fun h1 x
      change (U₀.detChar x : ℂ) = TauCeti.irreducibleCharacter ℂ i_triv x
      rw [hx1, Units.val_one, hi_triv]
    obtain ⟨V₀, _, ⟨i_res₀⟩, hV₀_det_ndvd⟩ :=
      FDRep.exists_simple_extension_of_isPGroup_quotient hp hGL_p U₀ hi₀_I
        (hU₀_dim.symm ▸ hp.not_dvd_one)
        (not_dvd_orderOf_detChar_of_inertia_eq_top_piResidual hp hi₀_I)
    let χ : G →* ℂˣ := V₀.detChar
    have hχ_ne1 : χ ≠ 1 := fun h1 ↦ hU₀_det_ne1 <| by
      rw [← FDRep.detChar_eq_of_iso i_res₀, FDRep.detChar_actionRes, show V₀.detChar = 1 from h1]
      ext; rfl
    let K : Subgroup G := χ.ker
    have hK_lt : K < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      hχ_ne1 (MonoidHom.ext fun g ↦ MonoidHom.mem_ker.mp
        (show g ∈ K from htop ▸ Subgroup.mem_top g))
    have hK_idx_ndvd : ¬ p ∣ K.index := fun hdvd ↦ by
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv] at hdvd
      have : Finite χ.range := Finite.of_surjective χ.rangeRestrict χ.rangeRestrict_surjective
      let _ : Fintype χ.range := Fintype.ofFinite χ.range
      rw [Nat.card_eq_fintype_card] at hdvd
      obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
      obtain ⟨g, hg⟩ := z.property
      have hzm : z ^ orderOf χ = 1 := Subtype.ext <| by
        change z.val ^ orderOf χ = 1
        have h1 : (χ ^ orderOf χ) g = 1 := by rw [pow_orderOf_eq_one]; rfl
        rw [MonoidHom.pow_apply] at h1; rwa [← hg]
      exact hV₀_det_ndvd (hz_ord ▸ orderOf_dvd_of_pow_eq_one hzm)
    have hGK_comm : IsMulCommutative (G ⧸ K) :=
      ⟨⟨fun a b ↦ (QuotientGroup.quotientKerEquivRange χ).injective
        (by rw [map_mul, map_mul, mul_comm])⟩⟩
    have hK_pnil : Group.IsPNilpotent p K := hT2 hK_lt hK_idx_ndvd
    let O_K : Subgroup K := Subgroup.piCore ({p}ᶜ : Set ℕ) K
    have hOK_map_norm : (O_K.map K.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
    have hOK_bot : O_K = ⊥ := (Subgroup.map_eq_bot_iff_of_injective O_K K.subtype_injective).mp
      (le_bot_iff.mp (hT4 ▸ Subgroup.le_piCore_of_isPiGroup
        ((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) K).map K.subtype)))
    have hK_p : IsPGroup p K :=
      ((Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hK_pnil).of_equiv
        (QuotientGroup.quotientMulEquivOfEq hOK_bot)).of_equiv QuotientGroup.quotientBot
    let K' : Subgroup G := (commutator K).map K.subtype
    have hK'_norm : K'.Normal := ConjAct.normal_of_characteristic_of_normal
    by_cases hK'_bot : K' = ⊥
    · have : IsMulCommutative K := (commutator_eq_bot_iff K).mp
        ((Subgroup.map_eq_bot_iff_of_injective (commutator K) K.subtype_injective).mp hK'_bot)
      have hall_one : ∀ r : Fin (Nat.card (ConjClasses G)), TauCeti.characterDegree ℂ r = 1 :=
        fun r ↦ by
          let W_r : FDRep ℂ G := FDRep.of (TauCeti.irreducibleRepresentation ℂ r)
          have hdvd_idx : TauCeti.characterDegree ℂ r ∣ K.index := by
            have hd := W_r.finrank_dvd_index_of_normal_of_isMulCommutative K
            rwa [Module.finrank_fin_fun ℂ] at hd
          by_contra hne1
          exact hK_idx_ndvd ((hdeg r (lt_of_le_of_ne (TauCeti.characterDegree_pos ℂ r)
            (Ne.symm hne1))).trans hdvd_idx)
      let _ : Invertible (Nat.card G : ℂ) :=
        invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      have : IsMulCommutative G :=
        TauCeti.isMulCommutative_iff_forall_characterDegree_eq_one.mpr hall_one
      have : Group.IsNilpotent G := CommGroup.isNilpotent
      exact hnot ((Group.isNilpotent_iff_forall_isPNilpotent.mp inferInstance) p hp)
    · have hQ_pnil : Group.IsPNilpotent p (G ⧸ K') := hT3 K' hK'_bot
      let q := QuotientGroup.mk' K'
      let K_Q : Subgroup (G ⧸ K') := K.map q
      let M_Q : Subgroup (G ⧸ K') := Subgroup.piCore ({p}ᶜ : Set ℕ) (G ⧸ K')
      have hKQ_norm : K_Q.Normal :=
        Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective K')
      have hKQ_p : IsPGroup p K_Q := hK_p.map q
      have : Group.IsNilpotent K_Q := hKQ_p.isNilpotent
      have hdisj : Disjoint K_Q M_Q := IsPiGroup.disjoint_of_disjoint disjoint_compl_right
        (isPiGroup_singleton_iff_isPGroup.mpr hKQ_p)
        (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) (G ⧸ K'))
      have hK'K : K' ≤ K := Subgroup.map_subtype_le (commutator K)
      let π_GK : G ⧸ K' →* G ⧸ K :=
        QuotientGroup.lift K' (QuotientGroup.mk' K) ((QuotientGroup.ker_mk' K).symm ▸ hK'K)
      have hπ_surj : Function.Surjective π_GK := fun y ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K y; exact ⟨q g, rfl⟩
      have hπ_ker : π_GK.ker = K_Q := by
        ext y; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K' y
        rw [MonoidHom.mem_ker]
        have h1 : π_GK (q g) = 1 ↔ g ∈ K := QuotientGroup.eq_one_iff g
        rw [h1]
        refine ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨k, hk, hkq⟩ ↦ ?_⟩
        have hg_eq : g = k * (k⁻¹ * g) := by group
        exact hg_eq ▸ K.mul_mem hk (hK'K (QuotientGroup.eq.mp hkq))
      let ψ : M_Q →* G ⧸ K := π_GK.comp M_Q.subtype
      have hψ_inj : Function.Injective ψ :=
        (MonoidHom.ker_eq_bot_iff ψ).mp <| eq_bot_iff.mpr fun m hm ↦ Subgroup.mem_bot.mpr
          (Subtype.ext (Subgroup.disjoint_def.mp hdisj
              (hπ_ker ▸ MonoidHom.mem_ker.mp hm) m.property))
      have : IsMulCommutative M_Q :=
        ⟨⟨fun a b ↦ hψ_inj (by rw [map_mul, map_mul, mul_comm' (ψ a) (ψ b)])⟩⟩
      have : Group.IsNilpotent M_Q := CommGroup.isNilpotent
      have hsup_nil : Group.IsNilpotent ↥(K_Q ⊔ M_Q) := Subgroup.isNilpotent_sup_of_normal K_Q M_Q
      obtain ⟨b, hb⟩ :=
        IsPGroup.iff_card.mp (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hQ_pnil)
      have hidx_dvd_p : (K_Q ⊔ M_Q).index ∣ p ^ b := by
        rw [← hb, ← Subgroup.index_eq_card M_Q]; exact Subgroup.index_dvd_of_le le_sup_right
      have hKQ_idx : K_Q.index = K.index := by
        rw [Subgroup.index_eq_card K_Q, Subgroup.index_eq_card K]
        exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hπ_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective π_GK hπ_surj)).toEquiv
      have hidx_dvd_K : (K_Q ⊔ M_Q).index ∣ K.index :=
        hKQ_idx ▸ Subgroup.index_dvd_of_le le_sup_left
      obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).mp hidx_dvd_p
      have hc0 : c = 0 := by
        rcases c with _ | c'
        · rfl
        · refine False.elim (hK_idx_ndvd ((?_ : p ∣ (K_Q ⊔ M_Q).index).trans hidx_dvd_K))
          rw [hc, pow_succ']; exact dvd_mul_right p (p ^ c')
      have hsup_top : K_Q ⊔ M_Q = ⊤ := Subgroup.index_eq_one.mp (hc.trans (hc0 ▸ pow_zero p))
      have hQ_nil : Group.IsNilpotent (G ⧸ K') :=
        (Group.isNilpotent_congr ((MulEquiv.subgroupCongr hsup_top).trans Subgroup.topEquiv)).mp
          hsup_nil
      have hK'_frat : K' ≤ frattini G := (Subgroup.map_mono hK_p.commutator_le_frattini).trans
        (PaperLib.Subgroup.map_frattini_le_frattini_of_normal K)
      let π_frat : G ⧸ K' →* G ⧸ frattini G :=
        QuotientGroup.map K' (frattini G) (MonoidHom.id G) (by simpa using hK'_frat)
      have hπ_frat_surj : Function.Surjective π_frat := fun y ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) y; exact ⟨q g, rfl⟩
      have hfrat_nil : Group.IsNilpotent (G ⧸ frattini G) :=
        Group.isNilpotent_iff_forall_isPNilpotent.mpr fun r hr ↦
          ((Group.isNilpotent_iff_forall_isPNilpotent.mp hQ_nil) r hr).of_surjective
            π_frat hπ_frat_surj
      exact hnot ((Group.isNilpotent_iff_forall_isPNilpotent.mp
        (Group.isNilpotent_quotient_frattini_iff.mp hfrat_nil)) p hp)

end ThompsonTheorem

/-! ### 2. Normal-Subgroup Consequence -/

section NormalSubgroupThompson

/-- **Normal-subgroup version of Thompson's character-degree theorem.** Let `G` be a finite group,
`p` a prime, and `N ◁ G` a normal subgroup. If `p` divides `TauCeti.characterDegree ℂ i` for every
complex irreducible character row `i` whose kernel does not contain `N`, then `N` is `p`-nilpotent
(`Group.IsPNilpotent p N`). -/
theorem Subgroup.isPNilpotent_of_forall_irreducible_not_le_ker_dvd_characterDegree
    {p : ℕ} {G : Type u} [Group G] [Finite G] (hp : p.Prime) (N : Subgroup G) [N.Normal]
    (hdeg : ∀ i : Fin (Nat.card (ConjClasses G)),
      ¬ N ≤ (TauCeti.irreducibleRepresentation ℂ i).ker → p ∣ TauCeti.characterDegree ℂ i) :
    Group.IsPNilpotent p N := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  let H : Subgroup G := N ⊔ (P : Subgroup G)
  have hH_idx_ndvd : ¬ p ∣ H.index :=
    fun hd ↦ P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le le_sup_right))
  let N_H : Subgroup H := N.subgroupOf H
  have hH_pnil : Group.IsPNilpotent p H := by
    refine Group.isPNilpotent_of_forall_irreducible_dvd_characterDegree hp fun j hj ↦ ?_
    let ρ_j := TauCeti.irreducibleRepresentation ℂ j
    by_cases hker : N_H ≤ ρ_j.ker
    · have : Representation.IsTrivial (ρ_j.comp N_H.subtype) := ⟨fun n ↦ hker n.property⟩
      have : (ρ_j.ofQuotient N_H).IsIrreducible :=
        (ρ_j.isIrreducible_ofQuotient_iff N_H).mpr inferInstance
      let π : (P : Subgroup G) →* H ⧸ N_H :=
        (QuotientGroup.mk' N_H).comp (Subgroup.inclusion (le_sup_right : (P : Subgroup G) ≤ H))
      have hπ_surj : Function.Surjective π := fun q ↦ by
        have hsup_H : N_H ⊔ (P : Subgroup G).subgroupOf H = ⊤ := by
          apply Subgroup.map_injective H.subtype_injective
          rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le le_sup_left,
            Subgroup.map_subgroupOf_eq_of_le le_sup_right, Subgroup.map_top, Subgroup.range_subtype]
        obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N_H q
        have hh : h ∈ ((N_H ⊔ (P : Subgroup G).subgroupOf H : Subgroup H) : Set H) :=
          hsup_H ▸ Subgroup.mem_top h
        rw [Subgroup.normal_mul N_H ((P : Subgroup G).subgroupOf H)] at hh
        obtain ⟨n, hn, x, hx, hnx⟩ := Set.mem_mul.mp hh
        have hxH : (x : G) ∈ H := (le_sup_right : (P : Subgroup G) ≤ H) hx
        refine ⟨⟨(x : G), hx⟩, ?_⟩
        change QuotientGroup.mk' N_H ⟨(x : G), hxH⟩ = QuotientGroup.mk' N_H h
        have hx_eq : (⟨(x : G), hxH⟩ : H) = x := Subtype.ext rfl
        have hn_one : QuotientGroup.mk' N_H n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
        rw [hx_eq, ← hnx, map_mul, hn_one, one_mul]
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (P.isPGroup.of_surjective π hπ_surj)
      have hdvd_card : TauCeti.characterDegree ℂ j ∣ p ^ a := by
        rw [← ha]; simpa using Representation.finrank_dvd_card (ρ_j.ofQuotient N_H)
      obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp hdvd_card
      rcases b with _ | b'
      · rw [hb, pow_zero] at hj; omega
      · rw [hb, pow_succ']; exact dvd_mul_right p (p ^ b')
    · refine dvd_characterDegree_of_pprime_index_intertwiner hp hH_idx_ndvd j fun i ψ hinj ↦
        hdeg i fun hN_le ↦ hker fun n hn ↦ MonoidHom.mem_ker.mpr <| LinearMap.ext fun u ↦ hinj ?_
      have hcomm := LinearMap.congr_fun (FDRep.hom_hom_hom_comm ψ n) u
      have hn_ker : (H.resFDRep (FDRep.of (TauCeti.irreducibleRepresentation ℂ i))).ρ n = 1 :=
        MonoidHom.mem_ker.mp (hN_le hn)
      simpa [ρ_j, hn_ker] using hcomm
  exact (MulEquiv.isPNilpotent_congr (N.subgroupOfEquivOfLe (le_sup_left : N ≤ H))).mp
    (hH_pnil.subgroup N_H)

end NormalSubgroupThompson

/-! ### 3. Concrete `[Nontrivial]` Witnesses on `Equiv.Perm (Fin 3)` -/

section PermFinThreeWitnesses

private lemma not_isMulCommutative_perm_fin_three :
    ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := fun _ ↦ by
  have hcomm : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 1 2 =
      (Equiv.swap 1 2) * Equiv.swap 0 1 := mul_comm' _ _
  revert hcomm; decide

private lemma characterDegree_eq_two_of_one_lt_perm_fin_three
    {i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3))))}
    (hi : 1 < TauCeti.characterDegree ℂ i) : TauCeti.characterDegree ℂ i = 2 := by
  classical
  let G := Equiv.Perm (Fin 3)
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hcardG : Nat.card G = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  let L₁ := TauCeti.linearDegreeRows ℂ G
  have hcard_L₁ : L₁.card = 2 := by
    rw [TauCeti.card_linearDegreeRows_eq_card_abelianization,
      TauCeti.card_abelianization_perm_fin_three]
  have hi_notMem : i ∉ L₁ := by rw [TauCeti.mem_linearDegreeRows_iff]; omega
  have hsum_le := Finset.sum_le_sum_of_subset (f := fun j ↦ TauCeti.characterDegree ℂ j ^ 2)
    (Finset.subset_univ (Insert.insert i L₁))
  rw [Finset.sum_insert hi_notMem, TauCeti.sum_characterDegree_sq_eq_card, hcardG] at hsum_le
  have hsum_L₁ : ∑ j ∈ L₁, TauCeti.characterDegree ℂ j ^ 2 = 2 :=
    (Finset.sum_congr rfl fun j hj ↦ by
      rw [TauCeti.mem_linearDegreeRows_iff.mp hj, one_pow]).trans (by simp [hcard_L₁])
  rw [hsum_L₁] at hsum_le; nlinarith

private lemma exists_characterDegree_eq_two_perm_fin_three :
    ∃ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))),
      TauCeti.characterDegree ℂ i = 2 := by
  let G := Equiv.Perm (Fin 3)
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hnot_all : ¬ ∀ i : Fin (Nat.card (ConjClasses G)), TauCeti.characterDegree ℂ i = 1 :=
    fun hall ↦ not_isMulCommutative_perm_fin_three
      (TauCeti.isMulCommutative_iff_forall_characterDegree_eq_one.mpr hall)
  push Not at hnot_all; obtain ⟨i, hi_ne⟩ := hnot_all
  exact ⟨i, characterDegree_eq_two_of_one_lt_perm_fin_three
    (lt_of_le_of_ne (TauCeti.characterDegree_pos ℂ i) (Ne.symm hi_ne))⟩

/-- **Positive `[Nontrivial]` witness for Thompson's theorem on `Equiv.Perm (Fin 3)` at `p = 2`**:
`S₃` is nontrivial and non-abelian, admits a genuinely nonlinear complex irreducible character,
has every nonlinear complex irreducible character degree divisible by `2`, and is `2`-nilpotent. -/
theorem Group.isPNilpotent_two_perm_fin_three_thompson_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧ ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      (∃ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))),
        1 < TauCeti.characterDegree ℂ i) ∧
      (∀ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))),
        1 < TauCeti.characterDegree ℂ i → 2 ∣ TauCeti.characterDegree ℂ i) ∧
      Group.IsPNilpotent 2 (Equiv.Perm (Fin 3)) := by
  obtain ⟨i₀, hi₀⟩ := exists_characterDegree_eq_two_perm_fin_three
  have hdeg2 : ∀ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))),
      1 < TauCeti.characterDegree ℂ i → 2 ∣ TauCeti.characterDegree ℂ i := fun i hi ↦ by
    rw [characterDegree_eq_two_of_one_lt_perm_fin_three hi]
  exact ⟨inferInstance, not_isMulCommutative_perm_fin_three, ⟨i₀, by omega⟩, hdeg2,
    Group.isPNilpotent_of_forall_irreducible_dvd_characterDegree Nat.prime_two hdeg2⟩

/-- **Prime-sharpness counterexample on `Equiv.Perm (Fin 3)` at `p = 3`**: `3` divides
`|S₃| = 6`, `S₃` is **not** `3`-nilpotent, and `S₃` possesses a nonlinear complex irreducible
character whose degree (`2`) is not divisible by `3`. -/
theorem Group.not_isPNilpotent_three_perm_fin_three_thompson_sharpness :
    3 ∣ Nat.card (Equiv.Perm (Fin 3)) ∧ ¬ Group.IsPNilpotent 3 (Equiv.Perm (Fin 3)) ∧
      ∃ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))),
        1 < TauCeti.characterDegree ℂ i ∧ ¬ 3 ∣ TauCeti.characterDegree ℂ i := by
  obtain ⟨i₀, hi₀⟩ := exists_characterDegree_eq_two_perm_fin_three
  refine ⟨?_, Group.not_isPNilpotent_three_perm_fin_three, i₀, by omega, by omega⟩
  rw [Nat.card_perm, Nat.card_fin]; decide

end PermFinThreeWitnesses

end
