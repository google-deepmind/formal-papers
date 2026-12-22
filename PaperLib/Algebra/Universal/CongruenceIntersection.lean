module

public import PaperLib.Algebra.Universal.CongruenceIntersection.Basic

import PaperLib.Algebra.Universal.Modularity.Maltsev

/-!
# Discriminator, Dual Discriminator, and Filtral Varieties

This module builds on `CongruenceIntersection.Basic` to develop discriminator, dual discriminator,
and filtral varieties over `FirstOrder.Language`, plus separation and non-vacuity witnesses
(`classHSP {ZMod 2}`, `classHSP {BoolXor}`, and `InfUnaryModel`).

## Main declarations

- `IsDiscriminatorTermOn`, `IsDiscriminatorVariety`, `IsDiscriminatorTermOn.isSimpleStructure`,
  `IsDiscriminatorVariety.{isSimple_of_isSubdirectlyIrreducible, isCongruenceDistributiveClass,
  exists_pipTerm, hasPIP, hasEDPC, isFiltralVariety}`.
- `IsDualDiscriminatorTermOn`, `IsDualDiscriminatorVariety`,
  `IsDualDiscriminatorTermOn.isSimpleStructure`, `IsDualDiscriminatorVariety.*`.
- `IsFiltralVariety`, `IsFiltralVariety.{isSimple_of_isSubdirectlyIrreducible, hasEDPC,
  isCongruenceDistributiveClass, hasCIP}`.
- Separation witnesses: `boolRingDiscriminatorTerm`, `boolRingDualDiscriminatorTerm`,
  `*_classHSP_zmod2`, `not_*_classHSP_boolXor`, `InfUnaryModel`, `not_hasCIPOn_infUnaryModel`,
  `not_hasPIPOn_infUnaryModel`, `not_hasCIP_infUnaryModel`, `not_hasPIP_infUnaryModel`.
-/

@[expose] public section

universe u v w

open CategoryTheory (Bundled)
open PaperLib (IsDuallyBrouwerian dualDiff dualDiff_le_left dualDiff_le_iff le_sup_dualDiff)
open PaperLib.FirstOrder.Language (CompactCongruence)

namespace FirstOrder.Language

/-! ### Discriminator, Dual Discriminator, and Filtral Varieties -/

section DiscriminatorAndDualDiscriminator

/-- A ternary term `t : L.Term (Fin 3)` is a *discriminator term* on `M` if
`t^M(a, a, c) = c` and `t^M(a, b, c) = a` whenever `a ≠ b`. -/
def IsDiscriminatorTermOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (t : L.Term (Fin 3)) : Prop :=
  (∀ a c : M, t.realize ![a, a, c] = c) ∧ (∀ a b c : M, a ≠ b → t.realize ![a, b, c] = a)

/-- Definitional unfolding of `IsDiscriminatorTermOn L M t`. -/
theorem isDiscriminatorTermOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (t : L.Term (Fin 3)) :
    IsDiscriminatorTermOn L M t =
      ((∀ a c : M, t.realize ![a, a, c] = c) ∧
        (∀ a b c : M, a ≠ b → t.realize ![a, b, c] = a)) := rfl

/-- Characterization of `IsDiscriminatorTermOn L M t`. -/
@[grind =] theorem isDiscriminatorTermOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {t : L.Term (Fin 3)} :
    IsDiscriminatorTermOn L M t ↔
      (∀ a c : M, t.realize ![a, a, c] = c) ∧
      (∀ a b c : M, a ≠ b → t.realize ![a, b, c] = a) := Iff.rfl

/-- Conditional-expression characterization of `IsDiscriminatorTermOn L M t` under
`[DecidableEq M]`. -/
theorem isDiscriminatorTermOn_iff_ite {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [DecidableEq M] {t : L.Term (Fin 3)} :
    IsDiscriminatorTermOn L M t ↔ ∀ a b c : M, t.realize ![a, b, c] = if a = b then c else a :=
  ⟨fun ⟨h1, h2⟩ a b c ↦ by split_ifs with hab; exacts [hab ▸ h1 a c, h2 a b c hab],
   fun h ↦ ⟨fun a c ↦ by simpa using h a a c, fun a b c hab ↦ by simpa [hab] using h a b c⟩⟩

private lemma exists_ne_of_ne_bot {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {θ : L.Congruence M} (hne : θ ≠ ⊥) : ∃ a b : M, θ a b ∧ a ≠ b := by
  by_contra h; push Not at h
  exact hne (Congruence.ext fun x y ↦ ⟨h x y, fun hxy ↦ hxy ▸ θ.refl x⟩)

/-- Every nontrivial `L`-structure admitting a discriminator term is simple. -/
theorem IsDiscriminatorTermOn.isSimpleStructure {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nontrivial M] {t : L.Term (Fin 3)} (ht : IsDiscriminatorTermOn L M t) :
    IsSimpleStructure L M := by
  refine ⟨inferInstance, fun θ ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_⟩
  obtain ⟨a, b, hab, hne_ab⟩ := exists_ne_of_ne_bot hne
  have hrel : ∀ z : M, θ a z := fun z ↦ by
    have h := θ.realize_term_equiv t (v₁ := ![a, b, z]) (v₂ := ![a, a, z]) fun j ↦ by
      fin_cases j; exacts [θ.refl a, θ.symm hab, θ.refl z]
    rwa [ht.2 a b z hne_ab, ht.1 a z] at h
  exact Congruence.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ θ.trans (θ.symm (hrel x)) (hrel y)⟩

/-- A class `V` is a *discriminator variety* if `V` is an equational variety admitting a ternary
term `t : L.Term (Fin 3)` acting as the discriminator on every subdirectly irreducible member of
`V`. -/
def IsDiscriminatorVariety {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) : Prop :=
  IsEquationalVariety V ∧
    ∃ t : L.Term (Fin 3), ∀ M ∈ V, IsSubdirectlyIrreducible L M → IsDiscriminatorTermOn L M t

/-- Definitional unfolding of `IsDiscriminatorVariety V`. -/
theorem isDiscriminatorVariety_def {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) :
    IsDiscriminatorVariety V = (IsEquationalVariety V ∧ ∃ t : L.Term (Fin 3),
      ∀ M ∈ V, IsSubdirectlyIrreducible L M → IsDiscriminatorTermOn L M t) := rfl

/-- Characterization of `IsDiscriminatorVariety V`. -/
@[grind =] theorem isDiscriminatorVariety_iff {L : Language.{u, v}}
    {V : Set (Bundled.{w} L.Structure)} :
    IsDiscriminatorVariety V ↔ IsEquationalVariety V ∧ ∃ t : L.Term (Fin 3),
      ∀ M ∈ V, IsSubdirectlyIrreducible L M → IsDiscriminatorTermOn L M t := Iff.rfl

/-- A ternary term `d : L.Term (Fin 3)` is a *dual discriminator term* on `M` if
`d^M(a, a, c) = a` and `d^M(a, b, c) = c` whenever `a ≠ b`. -/
def IsDualDiscriminatorTermOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (d : L.Term (Fin 3)) : Prop :=
  (∀ a c : M, d.realize ![a, a, c] = a) ∧ (∀ a b c : M, a ≠ b → d.realize ![a, b, c] = c)

/-- Definitional unfolding of `IsDualDiscriminatorTermOn L M d`. -/
theorem isDualDiscriminatorTermOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (d : L.Term (Fin 3)) :
    IsDualDiscriminatorTermOn L M d =
      ((∀ a c : M, d.realize ![a, a, c] = a) ∧
        (∀ a b c : M, a ≠ b → d.realize ![a, b, c] = c)) := rfl

/-- Characterization of `IsDualDiscriminatorTermOn L M d`. -/
@[grind =] theorem isDualDiscriminatorTermOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {d : L.Term (Fin 3)} :
    IsDualDiscriminatorTermOn L M d ↔
      (∀ a c : M, d.realize ![a, a, c] = a) ∧
      (∀ a b c : M, a ≠ b → d.realize ![a, b, c] = c) := Iff.rfl

/-- Conditional-expression characterization of `IsDualDiscriminatorTermOn L M d` under
`[DecidableEq M]`. -/
theorem isDualDiscriminatorTermOn_iff_ite {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [DecidableEq M] {d : L.Term (Fin 3)} :
    IsDualDiscriminatorTermOn L M d ↔ ∀ a b c : M, d.realize ![a, b, c] = if a = b then a else c :=
  ⟨fun ⟨h1, h2⟩ a b c ↦ by split_ifs with hab; exacts [hab ▸ h1 a c, h2 a b c hab],
   fun h ↦ ⟨fun a c ↦ by simpa using h a a c, fun a b c hab ↦ by simpa [hab] using h a b c⟩⟩

/-- Every nontrivial `L`-structure admitting a dual discriminator term is simple. -/
theorem IsDualDiscriminatorTermOn.isSimpleStructure {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nontrivial M] {d : L.Term (Fin 3)} (hd : IsDualDiscriminatorTermOn L M d) :
    IsSimpleStructure L M := by
  refine ⟨inferInstance, fun θ ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_⟩
  obtain ⟨a, b, hab, hne_ab⟩ := exists_ne_of_ne_bot hne
  have hrel : ∀ z : M, θ a z := fun z ↦ by
    have h := θ.realize_term_equiv d (v₁ := ![a, a, z]) (v₂ := ![a, b, z]) fun j ↦ by
      fin_cases j; exacts [θ.refl a, hab, θ.refl z]
    rwa [hd.1 a z, hd.2 a b z hne_ab] at h
  exact Congruence.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ θ.trans (θ.symm (hrel x)) (hrel y)⟩

/-- A class `V` is a *dual discriminator variety* if `V` is an equational variety admitting a
ternary term `d : L.Term (Fin 3)` acting as the dual discriminator on every subdirectly irreducible
member of `V`. -/
def IsDualDiscriminatorVariety {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) : Prop :=
  IsEquationalVariety V ∧
    ∃ d : L.Term (Fin 3), ∀ M ∈ V, IsSubdirectlyIrreducible L M → IsDualDiscriminatorTermOn L M d

/-- Definitional unfolding of `IsDualDiscriminatorVariety V`. -/
theorem isDualDiscriminatorVariety_def {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) :
    IsDualDiscriminatorVariety V = (IsEquationalVariety V ∧ ∃ d : L.Term (Fin 3),
      ∀ M ∈ V, IsSubdirectlyIrreducible L M → IsDualDiscriminatorTermOn L M d) := rfl

/-- Characterization of `IsDualDiscriminatorVariety V`. -/
@[grind =] theorem isDualDiscriminatorVariety_iff {L : Language.{u, v}}
    {V : Set (Bundled.{w} L.Structure)} :
    IsDualDiscriminatorVariety V ↔ IsEquationalVariety V ∧ ∃ d : L.Term (Fin 3),
      ∀ M ∈ V, IsSubdirectlyIrreducible L M → IsDualDiscriminatorTermOn L M d := Iff.rfl

/-- An equational variety `V` is a *filtral variety* if for every family
`M : ι → Bundled L.Structure` of subdirectly irreducible algebras in `V` and every subdirect
embedding `e : S ↪[L] ∀ i, M i` with `S ∈ V`, every congruence on `S` is determined by a filter
`F : Filter ι` on equalizers. -/
def IsFiltralVariety {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) : Prop :=
  IsEquationalVariety V ∧
    ∀ (ι : Type w) (M : ι → Bundled.{w} L.Structure),
      (∀ i, M i ∈ V ∧ IsSubdirectlyIrreducible L (M i)) →
      ∀ (S : Bundled.{w} L.Structure), S ∈ V → ∀ (e : S ↪[L] ∀ i, M i), e.IsSubdirect →
      ∀ θ : L.Congruence S, ∃ F : Filter ι, ∀ x y : S, θ x y ↔ {i : ι | e x i = e y i} ∈ F

/-- Definitional unfolding of `IsFiltralVariety V`. -/
theorem isFiltralVariety_def {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) :
    IsFiltralVariety V = (IsEquationalVariety V ∧ ∀ (ι : Type w) (M : ι → Bundled.{w} L.Structure),
      (∀ i, M i ∈ V ∧ IsSubdirectlyIrreducible L (M i)) → ∀ (S : Bundled.{w} L.Structure), S ∈ V →
      ∀ (e : S ↪[L] ∀ i, M i), e.IsSubdirect →
      ∀ θ : L.Congruence S, ∃ F : Filter ι, ∀ x y : S, θ x y ↔ {i : ι | e x i = e y i} ∈ F) := rfl

/-- Characterization of `IsFiltralVariety V`. -/
@[grind =] theorem isFiltralVariety_iff {L : Language.{u, v}}
    {V : Set (Bundled.{w} L.Structure)} :
    IsFiltralVariety V ↔ IsEquationalVariety V ∧ ∀ (ι : Type w) (M : ι → Bundled.{w} L.Structure),
      (∀ i, M i ∈ V ∧ IsSubdirectlyIrreducible L (M i)) → ∀ (S : Bundled.{w} L.Structure), S ∈ V →
      ∀ (e : S ↪[L] ∀ i, M i), e.IsSubdirect →
      ∀ θ : L.Congruence S, ∃ F : Filter ι, ∀ x y : S, θ x y ↔ {i : ι | e x i = e y i} ∈ F :=
  Iff.rfl

private lemma principal_eq_top_of_simple_of_ne {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hS : IsSimpleStructure L M) {a b : M} (hab : a ≠ b) :
    Congruence.principal (L := L) a b = ⊤ :=
  (hS.eq_bot_or_eq_top _).resolve_left fun hbot ↦
    hab (Congruence.bot_rel.mp (hbot ▸ Congruence.self_principal a b))

namespace IsDiscriminatorVariety

variable {L : Language.{u, v}} {V : Set (Bundled.{w} L.Structure)}

/-- **Burris–Sankappanavar Simplicity**: every subdirectly irreducible member of a discriminator
variety is simple. -/
theorem isSimple_of_isSubdirectlyIrreducible (hV : IsDiscriminatorVariety V)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) (hSI : IsSubdirectlyIrreducible L M) :
    IsSimpleStructure L M :=
  let ⟨_, _, ht⟩ := hV; let _ := hSI.nontrivial; (ht M hM hSI).isSimpleStructure

/-- **Burris–Sankappanavar Congruence Distributivity**: every discriminator variety over an
algebraic language is congruence-distributive via the majority term `t(a, t(a, b, c), c)`. -/
theorem isCongruenceDistributiveClass [L.IsAlgebraic] (hV : IsDiscriminatorVariety V) :
    IsCongruenceDistributiveClass V := by
  obtain ⟨hEq, t, ht⟩ := hV
  let maj : L.Term (Fin 3) := t.subst ![Term.var 0, t, Term.var 2]
  have hmaj : ∀ {S : Type w} [L.Structure S] (x y z : S),
      maj.realize ![x, y, z] = t.realize ![x, t.realize ![x, y, z], z] := fun x y z ↦ by
    rw [Term.realize_subst]; exact congrArg t.realize (funext fun i ↦ by fin_cases i <;> rfl)
  have hrel3 : ∀ {S : Type w} [L.Structure S] (f : Fin 3 → Fin 2) (v : Fin 2 → S),
      (maj.relabel f).realize v = maj.realize ![v (f 0), v (f 1), v (f 2)] := fun f v ↦ by
    rw [Term.realize_relabel]; exact congrArg maj.realize (funext fun i ↦ by fin_cases i <;> rfl)
  intro M hM
  have hSI_eq : ∀ (f : Fin 3 → Fin 2) (r : Fin 2),
      (∀ S ∈ V, IsSubdirectlyIrreducible L S → ∀ v : Fin 2 → S,
        t.realize ![v (f 0), t.realize ![v (f 0), v (f 1), v (f 2)], v (f 2)] = v r) →
      ∀ x y : M, maj.realize ![![x, y] (f 0), ![x, y] (f 1), ![x, y] (f 2)] = ![x, y] r :=
    fun f r hS x y ↦ by
      have hsat := hEq.satisfiesEquation_of_forall_isSubdirectlyIrreducible
        (t₁ := maj.relabel f) (t₂ := Term.var r)
        (fun S hSm hSI ↦ satisfiesEquation_iff.mpr fun v ↦ by
          rw [hrel3, hmaj, Term.realize_var]; exact hS S hSm hSI v) hM
      have h := satisfiesEquation_iff.mp hsat ![x, y]; rwa [hrel3, Term.realize_var] at h
  have hdiag : ∀ x y : M, maj.realize ![x, y, x] = x := hSI_eq ![0, 1, 0] 0 fun S hS hSI v ↦ by
    change t.realize ![v 0, t.realize ![v 0, v 1, v 0], v 0] = v 0
    by_cases h01 : v 0 = v 1
    · rw [h01, (ht S hS hSI).1, (ht S hS hSI).1]
    · rw [(ht S hS hSI).2 _ _ _ h01, (ht S hS hSI).1]
  have heven : ∀ x z : M, maj.realize ![x, x, z] = x := hSI_eq ![0, 0, 1] 0 fun S hS hSI v ↦ by
    change t.realize ![v 0, t.realize ![v 0, v 0, v 1], v 1] = v 0
    rw [(ht S hS hSI).1]; by_cases h01 : v 0 = v 1
    · rw [h01, (ht S hS hSI).1]
    · rw [(ht S hS hSI).2 _ _ _ h01]
  have hodd : ∀ x z : M, maj.realize ![x, z, z] = z := hSI_eq ![0, 1, 1] 1 fun S hS hSI v ↦ by
    change t.realize ![v 0, t.realize ![v 0, v 1, v 1], v 1] = v 1
    by_cases h01 : v 0 = v 1
    · rw [h01, (ht S hS hSI).1, (ht S hS hSI).1]
    · rw [(ht S hS hSI).2 _ _ _ h01, (ht S hS hSI).1]
  exact IsJonssonTermSeqOn.isCongruenceDistributive (d := ![Term.var 0, maj, Term.var 2])
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
     fun i x y ↦ by fin_cases i; exacts [rfl, hdiag x y, rfl],
     fun i hi x z ↦ by fin_cases i; exacts [(heven x z).symm, (Nat.not_even_one hi).elim],
     fun i hi x z ↦ by fin_cases i; exacts [(Nat.not_odd_zero hi).elim, hodd x z]⟩

/-- **Burris–Sankappanavar Principal Intersection Term**: every discriminator variety over an
algebraic language admits a `4`-ary term `s` with `principal a b ⊓ principal c d =
principal (s^M a b c d) c` across all `M ∈ V`. -/
theorem exists_pipTerm [L.IsAlgebraic] (hV : IsDiscriminatorVariety V) :
    ∃ s : L.Term (Fin 4), ∀ M ∈ V, ∀ a b c d : M,
      Congruence.principal (L := L) a b ⊓ Congruence.principal (L := L) c d =
        Congruence.principal (L := L) (s.realize ![a, b, c, d]) c := by
  obtain ⟨hEq, t, ht⟩ := hV
  let t1 : L.Term (Fin 4) := t.subst ![Term.var 0, Term.var 1, Term.var 2]
  let t2 : L.Term (Fin 4) := t.subst ![Term.var 0, Term.var 1, Term.var 3]
  let s : L.Term (Fin 4) := t.subst ![t1, t2, Term.var 3]
  have hs_realize : ∀ {M : Type w} [L.Structure M] (a b c d : M),
      s.realize ![a, b, c, d] = t.realize ![t.realize ![a, b, c], t.realize ![a, b, d], d] :=
    fun a b c d ↦ by
      have hsub : ∀ {u : Fin 3 → L.Term (Fin 4)} {v : Fin 3 → _},
          (∀ i, (u i).realize ![a, b, c, d] = v i) →
            (t.subst u).realize ![a, b, c, d] = t.realize v :=
        fun h ↦ by rw [Term.realize_subst]; exact congrArg t.realize (funext h)
      exact hsub fun i ↦ by
        fin_cases i; exacts [hsub fun j ↦ by fin_cases j <;> rfl,
          hsub fun j ↦ by fin_cases j <;> rfl, rfl]
  have hSI : ∀ S ∈ V, IsSubdirectlyIrreducible L S →
      IsCongruenceIntersectionTermsOn L S (fun _ : Fin 1 ↦ s) (fun _ : Fin 1 ↦ Term.var 2) := by
    intro S hS hSSI a b c d
    have hsimp := IsDiscriminatorVariety.isSimple_of_isSubdirectlyIrreducible ⟨hEq, t, ht⟩ hS hSSI
    have htS := ht S hS hSSI; rw [iSup_unique, Term.realize_var, hs_realize]
    change Congruence.principal (L := L) a b ⊓ Congruence.principal (L := L) c d =
      Congruence.principal (L := L) (t.realize ![t.realize ![a, b, c], t.realize ![a, b, d], d]) c
    by_cases hab : a = b
    · subst hab; rw [Congruence.principal_self, bot_inf_eq, htS.1 a c, htS.1 a d]
      by_cases hcd : c = d
      · subst hcd; rw [htS.1 c c, Congruence.principal_self]
      · rw [htS.2 c d d hcd, Congruence.principal_self]
    · rw [principal_eq_top_of_simple_of_ne hsimp hab, top_inf_eq,
        htS.2 a b c hab, htS.2 a b d hab, htS.1 a d]
      by_cases hcd : c = d
      · subst hcd; rw [Congruence.principal_self]
      · rw [principal_eq_top_of_simple_of_ne hsimp hcd,
          principal_eq_top_of_simple_of_ne hsimp (Ne.symm hcd)]
  exact ⟨s, fun M hM a b c d ↦ by
    simpa [iSup_unique] using
      hEq.isCongruenceIntersectionTerms_of_forall_isSubdirectlyIrreducible hSI M hM a b c d⟩

/-- Every discriminator variety over an algebraic language has `HasPIP`. -/
theorem hasPIP [L.IsAlgebraic] (hV : IsDiscriminatorVariety V) : HasPIP V :=
  let ⟨s, hs⟩ := hV.exists_pipTerm
  fun M hM a b c d ↦ ⟨s.realize ![a, b, c, d], c, hs M hM a b c d⟩

/-- **Burris–Sankappanavar EDPC**: every discriminator variety over an algebraic language has
equationally definable principal congruences via `t(a, b, c) ≈ t(a, b, d)`. -/
theorem hasEDPC [L.IsAlgebraic] (hV : IsDiscriminatorVariety V) : HasEDPC V := by
  obtain ⟨hEq, t, ht⟩ := hV
  let p : Fin 1 → L.Term (Fin 4) := fun _ ↦ t.subst ![Term.var 0, Term.var 1, Term.var 2]
  let q : Fin 1 → L.Term (Fin 4) := fun _ ↦ t.subst ![Term.var 0, Term.var 1, Term.var 3]
  refine ⟨1, Nat.one_pos, p, q, hEq.definesPrincipalCongruences_of_forall_isSubdirectlyIrreducible
    fun S hS hSI a b c d ↦ ?_⟩
  have hsimp := IsDiscriminatorVariety.isSimple_of_isSubdirectlyIrreducible ⟨hEq, t, ht⟩ hS hSI
  have htS := ht S hS hSI
  have hp : (p 0).realize ![a, b, c, d] = t.realize ![a, b, c] := by
    rw [Term.realize_subst]; exact congrArg t.realize (funext fun i ↦ by fin_cases i <;> rfl)
  have hq : (q 0).realize ![a, b, c, d] = t.realize ![a, b, d] := by
    rw [Term.realize_subst]; exact congrArg t.realize (funext fun i ↦ by fin_cases i <;> rfl)
  rw [Fin.forall_fin_one, hp, hq]
  by_cases hab : a = b
  · subst hab; rw [Congruence.principal_self, Congruence.bot_rel, htS.1 a c, htS.1 a d]
  · rw [principal_eq_top_of_simple_of_ne hsimp hab, htS.2 a b c hab, htS.2 a b d hab]
    exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩

/-- Every discriminator variety is a filtral variety. -/
theorem isFiltralVariety (hV : IsDiscriminatorVariety V) : IsFiltralVariety V := by
  obtain ⟨hEq, t, ht⟩ := hV
  refine ⟨hEq, fun ι M hM S _ e _ θ ↦ ?_⟩
  by_cases hne : Nonempty S
  · obtain ⟨s₀⟩ := hne
    have hts : ∀ {x y z : S} (i : ι),
        e (t.realize ![x, y, z]) i = t.realize ![e x i, e y i, e z i] := fun i ↦ by
      change ((Hom.proj L (fun j ↦ (M j : Type w)) i).comp e.toHom) (t.realize _) = _
      rw [← HomClass.realize_term]; exact congrArg t.realize (funext fun j ↦ by fin_cases j <;> rfl)
    refine ⟨{
      sets := {A : Set ι | ∃ x y : S, θ x y ∧ {i : ι | e x i = e y i} ⊆ A}
      univ_sets := ⟨s₀, s₀, θ.refl s₀, Set.subset_univ _⟩
      sets_of_superset := fun ⟨x, y, hxy, hsub⟩ hAB ↦ ⟨x, y, hxy, hsub.trans hAB⟩
      inter_sets := fun ⟨x₁, y₁, h₁, hsub₁⟩ ⟨x₂, y₂, h₂, hsub₂⟩ ↦ ?_
    }, fun a b ↦ ⟨fun hab ↦ ⟨a, b, hab, Set.Subset.rfl⟩, fun ⟨x, y, hxy, hsub⟩ ↦ ?_⟩⟩
    · refine ⟨t.realize ![x₁, y₁, x₂], t.realize ![y₁, x₁, y₂],
        θ.realize_term_equiv t (fun j ↦ by fin_cases j; exacts [h₁, θ.symm h₁, h₂]), fun i hi ↦ ?_⟩
      change e (t.realize ![x₁, y₁, x₂]) i = e (t.realize ![y₁, x₁, y₂]) i at hi
      rw [hts i, hts i] at hi; have hti := ht (M i) (hM i).1 (hM i).2
      by_cases h1i : e x₁ i = e y₁ i
      · rw [h1i, hti.1, hti.1] at hi; exact ⟨hsub₁ h1i, hsub₂ hi⟩
      · rw [hti.2 _ _ _ h1i, hti.2 _ _ _ (Ne.symm h1i)] at hi; exact absurd hi h1i
    · have hdiag : ∀ z : S, t.realize ![x, x, z] = z := fun z ↦ e.injective <| funext fun i ↦ by
        rw [hts i, (ht (M i) (hM i).1 (hM i).2).1]
      have hmid : t.realize ![x, y, a] = t.realize ![x, y, b] := e.injective <| funext fun i ↦ by
        rw [hts i, hts i]; have hti := ht (M i) (hM i).1 (hM i).2
        by_cases hxi : e x i = e y i
        · rw [hxi, hti.1, hti.1]; exact hsub hxi
        · rw [hti.2 _ _ _ hxi, hti.2 _ _ _ hxi]
      have h1 : θ a (t.realize ![x, y, a]) := by
        conv_lhs => rw [← hdiag a]
        exact θ.realize_term_equiv t fun j ↦ by fin_cases j; exacts [θ.refl x, hxy, θ.refl a]
      have h2 : θ (t.realize ![x, y, b]) b := by
        conv_rhs => rw [← hdiag b]
        exact θ.realize_term_equiv t fun j ↦ by fin_cases j; exacts [θ.refl x, θ.symm hxy, θ.refl b]
      exact θ.trans h1 (hmid ▸ h2)
  · exact ⟨⊤, fun x ↦ (hne ⟨x⟩).elim⟩

end IsDiscriminatorVariety

namespace IsDualDiscriminatorVariety

variable {L : Language.{u, v}} {V : Set (Bundled.{w} L.Structure)}

/-- Every subdirectly irreducible member of a dual discriminator variety is simple. -/
theorem isSimple_of_isSubdirectlyIrreducible (hV : IsDualDiscriminatorVariety V)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) (hSI : IsSubdirectlyIrreducible L M) :
    IsSimpleStructure L M :=
  let ⟨_, _, hd⟩ := hV; let _ := hSI.nontrivial; (hd M hM hSI).isSimpleStructure

/-- Every dual discriminator variety over an algebraic language has equationally definable
principal congruences via `d(c, d(a, b, c), d) ≈ c` and `d(d, d(a, b, d), c) ≈ d`. -/
theorem hasEDPC [L.IsAlgebraic] (hV : IsDualDiscriminatorVariety V) : HasEDPC V := by
  obtain ⟨hEq, d, hd⟩ := hV
  let d1 : L.Term (Fin 4) := d.subst ![Term.var 0, Term.var 1, Term.var 2]
  let d2 : L.Term (Fin 4) := d.subst ![Term.var 0, Term.var 1, Term.var 3]
  let p : Fin 2 → L.Term (Fin 4) :=
    ![d.subst ![Term.var 2, d1, Term.var 3], d.subst ![Term.var 3, d2, Term.var 2] ]
  refine ⟨2, Nat.two_pos, p, ![Term.var 2, Term.var 3],
    hEq.definesPrincipalCongruences_of_forall_isSubdirectlyIrreducible fun S hS hSI a b c x ↦ ?_⟩
  have hsimp := IsDualDiscriminatorVariety.isSimple_of_isSubdirectlyIrreducible ⟨hEq, d, hd⟩ hS hSI
  have hdS := hd S hS hSI
  have hsub : ∀ {u : Fin 3 → L.Term (Fin 4)} {v : Fin 3 → S},
      (∀ i, (u i).realize ![a, b, c, x] = v i) → (d.subst u).realize ![a, b, c, x] = d.realize v :=
    fun h ↦ by rw [Term.realize_subst]; exact congrArg d.realize (funext h)
  have hp0 : (p 0).realize ![a, b, c, x] = d.realize ![c, d.realize ![a, b, c], x] :=
    hsub fun i ↦ by fin_cases i; exacts [rfl, hsub fun j ↦ by fin_cases j <;> rfl, rfl]
  have hp1 : (p 1).realize ![a, b, c, x] = d.realize ![x, d.realize ![a, b, x], c] :=
    hsub fun i ↦ by fin_cases i; exacts [rfl, hsub fun j ↦ by fin_cases j <;> rfl, rfl]
  rw [Fin.forall_fin_two, hp0, hp1]
  change Congruence.principal (L := L) a b c x ↔
    d.realize ![c, d.realize ![a, b, c], x] = c ∧ d.realize ![x, d.realize ![a, b, x], c] = x
  by_cases hab : a = b
  · subst hab; rw [Congruence.principal_self, Congruence.bot_rel, hdS.1 a c, hdS.1 a x]
    refine ⟨fun hcx ↦ hcx ▸ (Classical.em (c = a)).elim
      (fun hca ↦ hca ▸ ⟨hdS.1 c c, hdS.1 c c⟩) (fun hca ↦ ⟨hdS.2 c a c hca, hdS.2 c a c hca⟩), ?_⟩
    rintro ⟨h1, h2⟩; by_contra hne; by_cases hca : c = a
    · subst hca; exact hne (hdS.2 x c c (Ne.symm hne) ▸ h2)
    · exact hne (hdS.2 c a x hca ▸ h1).symm
  · rw [principal_eq_top_of_simple_of_ne hsimp hab, hdS.2 a b c hab, hdS.2 a b x hab,
      hdS.1 c x, hdS.1 x c]
    exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ trivial⟩

/-- Every dual discriminator variety over an algebraic language is congruence-distributive. -/
theorem isCongruenceDistributiveClass [L.IsAlgebraic] (hV : IsDualDiscriminatorVariety V) :
    IsCongruenceDistributiveClass V :=
  fun _ hM ↦ isCongruenceDistributive_iff.mpr
    (hV.1.isDistribLattice_congruence_of_hasEDPC hV.hasEDPC hM)

end IsDualDiscriminatorVariety

end DiscriminatorAndDualDiscriminator

/-! ### Filtral Varieties: Simplicity, Ultraproducts, EDPC, Distributivity, and CIP -/

section FiltralVarieties

namespace IsFiltralVariety

variable {L : Language.{u, v}}

/-- Every subdirectly irreducible member of a filtral variety is simple. -/
theorem isSimple_of_isSubdirectlyIrreducible {V : Set (Bundled.{w} L.Structure)}
    (hV : IsFiltralVariety V) {M : Bundled.{w} L.Structure} (hM : M ∈ V)
    (hSI : IsSubdirectlyIrreducible L M) : IsSimpleStructure L M := by
  refine ⟨hSI.nontrivial, fun θ ↦ ?_⟩
  obtain ⟨F, hF⟩ := hV.2 PUnit.{w + 1} (fun _ ↦ M) (fun _ ↦ ⟨hM, hSI⟩) M hM
    (Embedding.piDiag L PUnit.{w + 1} M) (Embedding.isSubdirect_piDiag L PUnit.{w + 1} M) θ
  by_cases hempty : (∅ : Set PUnit.{w + 1}) ∈ F
  · exact Or.inr <| Congruence.ext fun x y ↦ ⟨fun _ ↦ trivial,
      fun _ ↦ (hF x y).mpr (Filter.mem_of_superset hempty (Set.empty_subset _))⟩
  · refine Or.inl <| Congruence.ext fun x y ↦ ⟨fun hxy ↦ by_contra fun hne ↦ ?_,
      fun hxy ↦ (Congruence.bot_rel.mp hxy) ▸ θ.refl x⟩
    have hset : {i : PUnit.{w + 1} | Embedding.piDiag L PUnit.{w + 1} M x i =
        Embedding.piDiag L PUnit.{w + 1} M y i} = ∅ := by
      ext _; simp [Congruence.bot_rel.not.mp hne]
    exact hempty (hset ▸ (hF x y).mp hxy)

private lemma isSimpleStructure_ultraproduct_of_si {V : Set (Bundled.{w} L.Structure)}
    (hV : IsFiltralVariety V) {ι : Type w} {M : ι → Bundled.{w} L.Structure}
    (hM : ∀ i, M i ∈ V ∧ IsSubdirectlyIrreducible L (M i)) (U : Ultrafilter ι) :
    IsSimpleStructure L ((U : Filter ι).Product fun i ↦ (M i : Type w)) := by
  classical
  choose a b hab using fun i : ι ↦ let _ := (hM i).2.nontrivial; exists_pair_ne (M i)
  let P := ∀ i : ι, M i
  let π : P →[L] (U : Filter ι).Product (fun i ↦ (M i : Type w)) :=
    ReducedProduct.mk L (fun i ↦ (M i : Type w)) (U : Filter ι)
  have hnt : Nontrivial ((U : Filter ι).Product fun i ↦ (M i : Type w)) := ⟨π a, π b, fun h ↦ by
    have hempty : {i : ι | a i = b i} = ∅ := by ext i; simp [hab i]
    exact Filter.empty_notMem (U : Filter ι) (hempty ▸ ReducedProduct.mk_eq_mk_iff.mp h)⟩
  refine ⟨hnt, fun η ↦ ?_⟩
  have hP_sub : (Embedding.refl L P).IsSubdirect := fun i m ↦
    ⟨fun j ↦ if h : j = i then h ▸ m else a j, by
      change (if h : i = i then h ▸ m else a i) = m; simp⟩
  obtain ⟨F, hF⟩ := hV.2 ι M hM (Bundled.of (c := L.Structure) P)
    (hV.1.pi_mem fun i ↦ (hM i).1) (Embedding.refl L P) hP_sub (η.comap π)
  have hU_sub_F : ∀ A ∈ (U : Filter ι), A ∈ F := fun A hA ↦ by
    let y : P := fun i ↦ if i ∈ A then a i else b i
    have hset : {i : ι | a i = y i} = A := by ext i; by_cases hi : i ∈ A <;> simp [y, hi, hab i]
    have hker : π a = π y := ReducedProduct.mk_eq_mk_iff.mpr (by
      change {i : ι | a i = y i} ∈ (U : Filter ι); rwa [hset])
    exact hset ▸ (hF a y).mp (by rw [Congruence.comap_rel, hker]; exact η.refl _)
  by_cases hempty : (∅ : Set ι) ∈ F
  · right; refine Congruence.ext fun u v ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := ReducedProduct.mk_surjective L _ _ u
    obtain ⟨y, rfl⟩ := ReducedProduct.mk_surjective L _ _ v
    exact (hF x y).mpr (Filter.mem_of_superset hempty (Set.empty_subset _))
  · left; refine Congruence.ext fun u v ↦ ⟨fun huv ↦ ?_,
      fun huv ↦ (Congruence.bot_rel.mp huv) ▸ η.refl u⟩
    obtain ⟨x, rfl⟩ := ReducedProduct.mk_surjective L _ _ u
    obtain ⟨y, rfl⟩ := ReducedProduct.mk_surjective L _ _ v
    have hS_F : {i : ι | x i = y i} ∈ F := (hF x y).mp huv
    refine Congruence.bot_rel.mpr (ReducedProduct.mk_eq_mk_iff.mpr <| by_contra fun hnot ↦ ?_)
    have hinter := F.inter_sets hS_F (hU_sub_F _ (Ultrafilter.compl_mem_iff_notMem.mpr hnot))
    rw [Set.inter_compl_self] at hinter; exact hempty hinter

private lemma mem_variety_of_surjective {V : Set (Bundled.{w} L.Structure)}
    (hV : IsEquationalVariety V) {A B : Bundled.{w} L.Structure} (hA : A ∈ V)
    (f : A →[L] B) (hf : Function.Surjective f) : B ∈ V :=
  let ⟨_, hEq⟩ := hV; hEq ▸ fun e he ↦ (hEq ▸ hA : A ∈ _) e he |>.of_surjective f hf

/-- **Filtral EDPC Theorem**: every filtral variety over an algebraic language has equationally
definable principal congruences. -/
theorem hasEDPC [L.IsAlgebraic] {V : Set (Bundled.{max u w} L.Structure)}
    (hV : IsFiltralVariety V) : HasEDPC V := by
  classical
  have hsub_si : ∀ {M : Bundled.{max u w} L.Structure}, M ∈ V → IsSubdirectlyIrreducible L M →
      ∀ (B : L.Substructure M), Nontrivial B → IsSimpleStructure L B := fun {M} hM hSI B hntB ↦ by
    let ι : Type (max u w) := ULift.{max u w} ℕ
    let T : L.Substructure (ι → M) :=
      { carrier := {f : ι → M | ∃ b : B, ∃ N : ℕ, ∀ n : ι, N ≤ n.down → f n = (b : M)}
        fun_mem := fun {k} op fs hfs ↦ by
          choose b N hbN using hfs
          exact ⟨Structure.funMap op b, Finset.univ.sup N, fun n hn ↦
            congrArg (Structure.funMap op) (funext fun r ↦
              hbN r n (le_trans (Finset.le_sup (Finset.mem_univ r)) hn))⟩ }
    have hT_sub : T.subtype.IsSubdirect := by
      obtain ⟨b₀, _, _⟩ := exists_pair_ne B; intro n₀ m
      refine ⟨⟨fun n ↦ if n = n₀ then m else (b₀ : M), b₀, n₀.down + 1, fun n hn ↦ ?_⟩, by simp⟩
      have hne : n ≠ n₀ := fun h ↦ by subst h; omega
      simp [hne]
    have hlim_uniq : ∀ (f : T) (b : B) (N : ℕ),
        (∀ n : ι, N ≤ n.down → f.val n = (b : M)) → f.property.choose = b := fun f b N hN ↦ by
      obtain ⟨N', hN'⟩ := f.property.choose_spec
      exact Subtype.ext <|
        (hN' ⟨max N N'⟩ (le_max_right N N')).symm.trans (hN ⟨max N N'⟩ (le_max_left N N'))
    let lim : T →[L] B :=
      { toFun := fun f ↦ f.property.choose
        map_fun' := fun {k} op fs ↦ by
          choose N hN using fun r : Fin k ↦ (fs r).property.choose_spec
          exact hlim_uniq _ _ (Finset.univ.sup N) fun n hn ↦ congrArg (Structure.funMap op)
            (funext fun r ↦ hN r n (le_trans (Finset.le_sup (Finset.mem_univ r)) hn))
        map_rel' := fun {_} r ↦ isEmptyElim r }
    let constT : B → T := fun b ↦ ⟨fun _ ↦ (b : M), ⟨b, 0, fun _ _ ↦ rfl⟩⟩
    have hlim_const : ∀ b : B, lim (constT b) = b := fun b ↦ hlim_uniq (constT b) b 0 fun _ _ ↦ rfl
    refine ⟨hntB, fun θ ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_⟩
    obtain ⟨a, b, hab, hne_ab⟩ := exists_ne_of_ne_bot hne
    obtain ⟨F, hF⟩ := hV.2 ι (fun _ ↦ M) (fun _ ↦ ⟨hM, hSI⟩) (Bundled.of (c := L.Structure) T)
      (hV.1.substructure_mem (hV.1.pi_mem fun _ : ι ↦ hM) T) T.subtype hT_sub (θ.comap lim)
    have hempty : (∅ : Set ι) ∈ F := by
      have hset : {n : ι | T.subtype (constT a) n = T.subtype (constT b) n} = ∅ := by
        ext n; simp [constT, Subtype.val_injective.ne hne_ab]
      exact hset ▸ (hF (constT a) (constT b)).mp (by
        rw [Congruence.comap_rel, hlim_const, hlim_const]; exact hab)
    refine Congruence.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hxy := (hF (constT x) (constT y)).mpr (Filter.mem_of_superset hempty (Set.empty_subset _))
    rwa [Congruence.comap_rel, hlim_const, hlim_const] at hxy
  let Φ : Set (L.Term (Fin 4) × L.Term (Fin 4)) :=
    {pq | ∀ S ∈ V, IsSubdirectlyIrreducible L S → ∀ a b c d : S,
      (a ≠ b ∨ c = d) → pq.1.realize ![a, b, c, d] = pq.2.realize ![a, b, c, d]}
  have hsep : ∀ (M₀ : Bundled.{max u w} L.Structure), M₀ ∈ V → IsSubdirectlyIrreducible L M₀ →
      ∀ a₀ c₀ d₀ : M₀, c₀ ≠ d₀ →
        ∃ pq ∈ Φ, pq.1.realize ![a₀, a₀, c₀, d₀] ≠ pq.2.realize ![a₀, a₀, c₀, d₀] := by
    intro M₀ hM₀ hSI₀ a₀ c₀ d₀ hcd₀; by_contra hno; push Not at hno
    let J : Type u := {pq : L.Term (Fin 4) × L.Term (Fin 4) // pq ∉ Φ}
    have hexJ : ∀ j : J, ∃ (Mj : Bundled.{max u w} L.Structure) (_ : Mj ∈ V)
        (_ : IsSubdirectlyIrreducible L Mj) (vj : Fin 4 → Mj),
        (vj 0 ≠ vj 1 ∨ vj 2 = vj 3) ∧ j.val.1.realize vj ≠ j.val.2.realize vj := fun j ↦ by
      have hj : ¬ (∀ S ∈ V, IsSubdirectlyIrreducible L S → ∀ a b c d : S,
          (a ≠ b ∨ c = d) → j.val.1.realize ![a, b, c, d] = j.val.2.realize ![a, b, c, d]) :=
              j.property
      push Not at hj; obtain ⟨Mj, hMj, hSIj, a, b, c, d, hcond, hne⟩ := hj
      exact ⟨Mj, hMj, hSIj, ![a, b, c, d], hcond, hne⟩
    choose Mj hMj hSIj vj hvcond hvne using hexJ
    let ιAll : Type (max u w) := ULift.{max u w} (Option J)
    let N : ιAll → Bundled.{max u w} L.Structure := fun o ↦ match o.down with
      | none => M₀ | some j => Mj j
    let wAll : Fin 4 → (∀ o : ιAll, N o) := fun r ⟨o⟩ ↦ match o with
      | none => (![a₀, a₀, c₀, d₀] : Fin 4 → M₀) r | some j => vj j r
    let S₀ : L.Substructure (∀ o : ιAll, N o) := (Term.evalHom wAll).range
    let πJ (j : J) : S₀ →[L] Mj j :=
      (Hom.proj L (fun o ↦ (N o : Type (max u w))) ⟨some j⟩).comp S₀.subtype.toHom
    let Bj (j : J) : L.Substructure (Mj j) := (πJ j).range
    have hBj_mem : ∀ j : J, Bundled.of (c := L.Structure) (Bj j) ∈ V ∧
        IsSubdirectlyIrreducible L (Bj j) := fun j ↦ by
      have hnt : Nontrivial (Bj j) := by
        let x1 : S₀ := ⟨j.val.1.realize wAll, j.val.1, rfl⟩
        let x2 : S₀ := ⟨j.val.2.realize wAll, j.val.2, rfl⟩
        refine ⟨⟨πJ j x1, x1, rfl⟩, ⟨πJ j x2, x2, rfl⟩, fun h ↦ hvne j ?_⟩
        simpa [πJ, x1, x2, Term.realize_pi_apply, wAll] using congrArg Subtype.val h
      exact ⟨hV.1.substructure_mem (hMj j) (Bj j),
        (hsub_si (hMj j) (hSIj j) (Bj j) hnt).isSubdirectlyIrreducible⟩
    let ιJ : Type (max u w) := ULift.{max u w} J
    let E_hom : S₀ →[L] ∀ j : ιJ, Bj j.down :=
      Hom.pi fun j ↦ (πJ j.down).codRestrict (Bj j.down) fun x ↦ ⟨x, rfl⟩
    have hE_inj : Function.Injective E_hom := by
      rintro ⟨_, p, rfl⟩ ⟨_, q, rfl⟩ hEq
      have hJ_eq : ∀ j : J, p.realize (vj j) = q.realize (vj j) := fun j ↦ by
        have hj := congrArg Subtype.val (congrFun hEq ⟨j⟩)
        change p.realize wAll ⟨some j⟩ = q.realize wAll ⟨some j⟩ at hj
        simpa [Term.realize_pi_apply, wAll] using hj
      have hpq_Φ : (p, q) ∈ Φ := by_contra fun hnot ↦ hvne ⟨(p, q), hnot⟩ (hJ_eq ⟨(p, q), hnot⟩)
      apply Subtype.ext; funext ⟨o⟩; cases o with
      | none => simpa [Term.realize_pi_apply, wAll] using hno (p, q) hpq_Φ
      | some j => simpa [Term.realize_pi_apply, wAll] using hJ_eq j
    let E : S₀ ↪[L] ∀ j : ιJ, Bj j.down := Embedding.ofInjective hE_inj
    let wS (r : Fin 4) : S₀ := ⟨wAll r, Term.var r, rfl⟩
    have hEval : ∀ (r : Fin 4) (j : ιJ), (E (wS r) j : Mj j.down) = vj j.down r := fun _ _ ↦ rfl
    obtain ⟨F, hF⟩ := hV.2 ιJ (fun j ↦ Bundled.of (c := L.Structure) (Bj j.down))
      (fun j ↦ hBj_mem j.down) (Bundled.of (c := L.Structure) S₀)
      (hV.1.substructure_mem (hV.1.pi_mem fun ⟨o⟩ ↦ by cases o; exacts [hM₀, hMj _]) S₀)
      E (fun j ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩) (Congruence.principal (wS 0) (wS 1))
    have h23 : Congruence.principal (L := L) (wS 0) (wS 1) (wS 2) (wS 3) :=
      (hF (wS 2) (wS 3)).mpr <| Filter.mem_of_superset
        ((hF (wS 0) (wS 1)).mp (Congruence.self_principal _ _)) fun j hj ↦ by
          have hv01 : vj j.down 0 = vj j.down 1 := by simpa [hEval] using congrArg Subtype.val hj
          exact Subtype.ext (by simpa [hEval] using (hvcond j.down).resolve_left (not_not.mpr hv01))
    let π0 : S₀ →[L] M₀ :=
      (Hom.proj L (fun o ↦ (N o : Type (max u w))) ⟨none⟩).comp S₀.subtype.toHom
    have hpush := Congruence.rel_map_of_rel (φ := π0) h23
    rw [Congruence.map_principal] at hpush
    change Congruence.principal (L := L) a₀ a₀ c₀ d₀ at hpush
    rw [Congruence.principal_self, Congruence.bot_rel] at hpush; exact hcd₀ hpush
  have hfin : ∃ S₀ : Finset (L.Term (Fin 4) × L.Term (Fin 4)), (↑S₀ : Set _) ⊆ Φ ∧
      ∀ (M : Bundled.{max u w} L.Structure), M ∈ V → IsSubdirectlyIrreducible L M →
        ∀ a c d : M, c ≠ d →
          ∃ pq ∈ S₀, pq.1.realize ![a, a, c, d] ≠ pq.2.realize ![a, a, c, d] := by
    by_contra hno; push Not at hno
    let I : Type u := {s : Finset (L.Term (Fin 4) × L.Term (Fin 4)) // (↑s : Set _) ⊆ Φ}
    let I' : Type (max u w) := ULift.{max u w} I
    choose Mi hMi hSIi ai ci di hcdi hagree using fun i : I' ↦ hno i.down.val i.down.property
    let 𝒢 : Set (Set I') := {A | ∃ s : I, A = {i : I' | s.val ⊆ i.down.val}}
    have hneBot : (Filter.generate 𝒢).NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
      obtain ⟨t, ht, hfin_t, hsub⟩ :=
        Filter.mem_generate_iff.mp (hbot ▸ Filter.empty_mem_iff_bot.mpr rfl : (∅ : Set I') ∈ _)
      choose sf hsf using fun A (hA : A ∈ t) ↦ (ht hA : ∃ s : I, A = {i : I' | s.val ⊆ i.down.val})
      let sUnion : Finset (L.Term (Fin 4) × L.Term (Fin 4)) :=
        hfin_t.toFinset.biUnion fun A ↦ if hA : A ∈ t then (sf A hA).val else ∅
      have hsU_sub : (↑sUnion : Set _) ⊆ Φ := fun pq hpq ↦ by
        obtain ⟨A, hAf, hpqA⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hpq)
        have hAt : A ∈ t := (Set.Finite.mem_toFinset hfin_t).mp hAf
        simp only [hAt, dite_true] at hpqA; exact (sf A hAt).property hpqA
      exact hsub (a := (⟨⟨sUnion, hsU_sub⟩⟩ : I')) <| Set.mem_sInter.mpr fun A hAt ↦ by
        rw [hsf A hAt]; intro pq hpq
        exact Finset.mem_biUnion.mpr ⟨A, (Set.Finite.mem_toFinset hfin_t).mpr hAt,
          by simp only [hAt, dite_true]; exact hpq⟩
    obtain ⟨U, hU_le⟩ := Ultrafilter.exists_le (Filter.generate 𝒢)
    let Q := (U : Filter I').Product fun i : I' ↦ (Mi i : Type (max u w))
    let πQ : (∀ i : I', Mi i) →[L] Q :=
      ReducedProduct.mk L (fun i : I' ↦ (Mi i : Type (max u w))) (U : Filter I')
    have hQ_mem : Bundled.of (c := L.Structure) Q ∈ V :=
      mem_variety_of_surjective hV.1 (hV.1.pi_mem hMi) πQ (ReducedProduct.mk_surjective L _ _)
    have hQ_SI : IsSubdirectlyIrreducible L Q :=
      (isSimpleStructure_ultraproduct_of_si hV (fun i ↦ ⟨hMi i, hSIi i⟩) U).isSubdirectlyIrreducible
    have hcdQ : πQ ci ≠ πQ di := fun h ↦ by
      have hempty : {i : I' | ci i = di i} = ∅ := by ext i; simp [hcdi i]
      exact Filter.empty_notMem (U : Filter I') (hempty ▸ ReducedProduct.mk_eq_mk_iff.mp h)
    obtain ⟨pq, hpqΦ, hpq_ne⟩ :=
      hsep (Bundled.of (c := L.Structure) Q) hQ_mem hQ_SI (πQ ai) (πQ ci) (πQ di) hcdQ
    have hmemU : {i : I' | ({pq} : Finset _) ⊆ i.down.val} ∈ (U : Filter I') :=
      hU_le (Filter.mem_generate_of_mem
        ⟨⟨{pq}, by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hpqΦ⟩, rfl⟩)
    have hev_eq : ∀ᶠ i : I' in (U : Filter I'),
        pq.1.realize ![ai i, ai i, ci i, di i] = pq.2.realize ![ai i, ai i, ci i, di i] :=
      Filter.mem_of_superset hmemU fun i hi ↦ hagree i pq (hi (Finset.mem_singleton_self pq))
    refine hpq_ne <| ?_
    let xs : Fin 4 → ∀ i : I', Mi i := ![ai, ai, ci, di]
    have hcast : (![πQ ai, πQ ai, πQ ci, πQ di] : Fin 4 → Q) = πQ ∘ xs :=
      funext fun r ↦ by fin_cases r <;> rfl
    rw [hcast, HomClass.realize_term πQ, HomClass.realize_term πQ]
    refine ReducedProduct.mk_eq_mk_iff.mpr (hev_eq.mono fun i hi ↦ ?_)
    rw [Term.realize_pi_apply, Term.realize_pi_apply]
    rwa [show (fun r : Fin 4 ↦ xs r i) = ![ai i, ai i, ci i, di i] from
      funext fun r ↦ by fin_cases r <;> rfl]
  obtain ⟨S₀, hS₀_sub, hS₀_sep⟩ := hfin
  let eS : Fin S₀.card ≃ S₀ := S₀.equivFin.symm
  refine hasEDPC_iff_exists.mpr ⟨S₀.card, fun i ↦ (eS i).val.1, fun i ↦ (eS i).val.2,
    hV.1.definesPrincipalCongruences_of_forall_isSubdirectlyIrreducible fun S hS hSI a b c d ↦ ?_⟩
  have hsimp := hV.isSimple_of_isSubdirectlyIrreducible hS hSI
  refine ⟨fun hcd i ↦ hS₀_sub (eS i).property S hS hSI a b c d ?_, fun heq ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab; rw [Congruence.principal_self, Congruence.bot_rel] at hcd; exact Or.inr hcd
    · exact Or.inl hab
  · by_cases hab : a = b
    · subst hab; rw [Congruence.principal_self, Congruence.bot_rel]; by_contra hcd
      obtain ⟨pq, hpq, hne⟩ := hS₀_sep S hS hSI a c d hcd
      have hi := heq (eS.symm ⟨pq, hpq⟩)
      rw [congrArg Subtype.val (eS.apply_symm_apply _)] at hi; exact hne hi
    · rw [principal_eq_top_of_simple_of_ne hsimp hab]; trivial

/-- Every filtral variety over an algebraic language is congruence-distributive. -/
theorem isCongruenceDistributiveClass [L.IsAlgebraic] {V : Set (Bundled.{max u w} L.Structure)}
    (hV : IsFiltralVariety V) : IsCongruenceDistributiveClass V :=
  fun _ hM ↦ isCongruenceDistributive_iff.mpr
    (hV.1.isDistribLattice_congruence_of_hasEDPC hV.hasEDPC hM)

/-- Every filtral variety over an algebraic language has the compact intersection property
(`HasCIP`). -/
theorem hasCIP [L.IsAlgebraic] {V : Set (Bundled.{max u w} L.Structure)}
    (hV : IsFiltralVariety V) : HasCIP V := by
  have hedpc := hV.hasEDPC; intro M hM α β hα hβ
  have _ : IsDuallyBrouwerian (CompactCongruence L M) := hV.1.isDuallyBrouwerian_of_hasEDPC hedpc hM
  let αc : CompactCongruence L M := ⟨α, hα⟩; let βc : CompactCongruence L M := ⟨β, hβ⟩
  let δc : CompactCongruence L M := dualDiff αc (dualDiff αc βc)
  suffices hEq : α ⊓ β = (δc : L.Congruence M) by rw [hEq]; exact δc.coe_isCompactElement
  refine le_antisymm ?_ (le_inf
    (PaperLib.FirstOrder.Language.CompactCongruence.coe_le_coe.mpr (dualDiff_le_left _ _))
    (PaperLib.FirstOrder.Language.CompactCongruence.coe_le_coe.mpr (show δc ≤ βc from
      dualDiff_le_iff.mpr (by rw [sup_comm]; exact le_sup_dualDiff αc βc))))
  rw [Congruence.eq_sInf_isCompletelyMeetIrred (δc : L.Congruence M)]
  refine le_sInf fun ψ ⟨hδψ, hψ_irred⟩ ↦ ?_
  have hψ_simp := hV.isSimple_of_isSubdirectlyIrreducible (hV.1.quotient_mem hM ψ)
    (Congruence.isSubdirectlyIrreducible_quotient_iff.mpr hψ_irred)
  by_cases hβψ : β ≤ ψ
  · exact inf_le_right.trans hβψ
  · have hβsup : β ⊔ ψ = ⊤ := by
      rcases hψ_simp.eq_bot_or_eq_top (ψ.correspondence ⟨β ⊔ ψ, le_sup_right⟩) with hbot | htop
      · exact (hβψ (le_sup_left.trans (congrArg Subtype.val <|
          ψ.correspondence.injective (hbot.trans ψ.correspondence_bot.symm)).le)).elim
      · exact congrArg Subtype.val <|
          ψ.correspondence.injective (htop.trans ψ.correspondence_top.symm)
    exact inf_le_left.trans
      ((PaperLib.FirstOrder.Language.CompactCongruence.dualDiff_le_iff_congruence.mp hδψ).trans
        (sup_le
          (PaperLib.FirstOrder.Language.CompactCongruence.dualDiff_le_iff_congruence.mpr
            (le_top.trans_eq hβsup.symm))
          le_rfl))

end IsFiltralVariety

end FiltralVarieties

/-! ### Separation and Non-Vacuity Witnesses -/

section SeparationWitnesses

/-- Local `CompatibleRing` instance equipping `ZMod 2` with its canonical `Language.ring`
structure. -/
@[instance_reducible] local instance instCompatibleRingZMod2ConInter :
    Ring.CompatibleRing (ZMod 2) := Ring.compatibleRingOfRing (ZMod 2)

/-- Discriminator term `x₂ + (x₀ + x₁) * (x₀ + x₂)` over `Language.ring` for Boolean rings. -/
def boolRingDiscriminatorTerm : Language.ring.Term (Fin 3) :=
  Term.var 2 + (Term.var 0 + Term.var 1) * (Term.var 0 + Term.var 2)

/-- Definitional unfolding of `boolRingDiscriminatorTerm`. -/
theorem boolRingDiscriminatorTerm_def :
    boolRingDiscriminatorTerm =
      Term.var 2 + (Term.var 0 + Term.var 1) * (Term.var 0 + Term.var 2) := rfl

/-- Dual discriminator term `x₀ + (x₀ + x₁) * (x₀ + x₂)` over `Language.ring` for Boolean rings. -/
def boolRingDualDiscriminatorTerm : Language.ring.Term (Fin 3) :=
  Term.var 0 + (Term.var 0 + Term.var 1) * (Term.var 0 + Term.var 2)

/-- Definitional unfolding of `boolRingDualDiscriminatorTerm`. -/
theorem boolRingDualDiscriminatorTerm_def :
    boolRingDualDiscriminatorTerm =
      Term.var 0 + (Term.var 0 + Term.var 1) * (Term.var 0 + Term.var 2) := rfl

private lemma classHSP_zmod2_subset_commRingClass_ci :
    classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)} ⊆ commRingClass.{0} := by
  conv_rhs => rw [isEquationalVariety_iff_eq_classHSP.mp isEquationalVariety_commRingClass.{0}]
  exact classHSP_mono (Set.singleton_subset_iff.mpr
    (mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing (ZMod 2)), rfl⟩))

private lemma zmod2_eq_transfer_ci {m : ℕ} {t₁ t₂ : Language.ring.Term (Fin m)}
    (hz : ∀ v : Fin m → ZMod 2, t₁.realize v = t₂.realize v)
    {M : Bundled.{0} Language.ring.Structure}
    (hM : M ∈ classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) (v : Fin m → M) :
    t₁.realize v = t₂.realize v :=
  satisfiesEquation_iff.mp
    (classHSP_subset_modelsFinEquations_finEquationalTheory _ hM ⟨m, t₁, t₂⟩ fun A hA ↦ by
      rw [Set.mem_singleton_iff] at hA; subst hA; exact satisfiesEquation_iff.mpr hz) v

private lemma eq_zero_or_eq_one_of_bool_commRing_si (R : Type) [CommRing R]
    [Ring.CompatibleRing R] (hchar : ∀ x : R, x + x = 0) (hidem : ∀ x : R, x * x = x)
    (hSI : IsSubdirectlyIrreducible Language.ring R) (e : R) : e = 0 ∨ e = 1 := by
  let mkCon (c : R) : Language.ring.Congruence R :=
    { toSetoid := ⟨fun u v ↦ c * u = c * v, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩
      fun_equiv' := fun {_} f {xs ys} hxy ↦ by cases f with
        | add => simp only [Ring.CompatibleRing.funMap_add, mul_add, hxy 0, hxy 1]
        | mul =>
          simp only [Ring.CompatibleRing.funMap_mul]
          rw [← mul_assoc, hxy 0, mul_comm c, mul_assoc, hxy 1, mul_left_comm]
        | neg => simp only [Ring.CompatibleRing.funMap_neg, mul_neg, hxy 0]
        | zero => simp only [Ring.CompatibleRing.funMap_zero]
        | one => simp only [Ring.CompatibleRing.funMap_one] }
  have hmeet : mkCon e ⊓ mkCon (1 + e) = ⊥ := Congruence.ext fun u v ↦
    ⟨fun ⟨h1, h2⟩ ↦ Congruence.bot_rel.mpr <| by
      have h : (e + (1 + e)) * u = (e + (1 + e)) * v := by rw [add_mul, h1, h2, ← add_mul]
      rwa [add_left_comm, hchar e, add_zero, one_mul, one_mul] at h,
     fun h ↦ (Congruence.bot_rel.mp h) ▸ ⟨rfl, rfl⟩⟩
  rcases (isSubdirectlyIrreducible_iff.mp hSI).infIrred.2 hmeet with h0 | h1
  · exact Or.inr <| Congruence.bot_rel.mp
      (h0 ▸ show mkCon e e 1 from by change e * e = e * 1; rw [hidem e, mul_one])
  · exact Or.inl <| Congruence.bot_rel.mp (h1 ▸ show mkCon (1 + e) e 0 from by
      change (1 + e) * e = (1 + e) * 0; rw [add_mul, one_mul, hidem e, hchar e, mul_zero])

private lemma zmod2_si_both_discriminators {M : Bundled.{0} Language.ring.Structure}
    (hM : M ∈ classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)})
    (hSI : IsSubdirectlyIrreducible Language.ring M) :
    IsDiscriminatorTermOn Language.ring M boolRingDiscriminatorTerm ∧
      IsDualDiscriminatorTermOn Language.ring M boolRingDualDiscriminatorTerm := by
  rcases M with ⟨R, str⟩
  obtain ⟨instCR, hstr⟩ := mem_commRingClass_iff.mp (classHSP_zmod2_subset_commRingClass_ci hM)
  change CommRing R at instCR
  change (@Ring.compatibleRingOfRing R
    instCR.toAdd instCR.toMul instCR.toNeg instCR.toOne instCR.toZero).toStructure = str at hstr
  have hchar_t := fun x : R ↦ zmod2_eq_transfer_ci (m := 1) (t₁ := Term.var 0 + Term.var 0)
    (t₂ := 0) (fun v ↦ by simpa using (by decide : ∀ z : ZMod 2, z + z = 0) (v 0)) hM ![x]
  have hidem_t := fun x : R ↦ zmod2_eq_transfer_ci (m := 1) (t₁ := Term.var 0 * Term.var 0)
    (t₂ := Term.var 0) (fun v ↦ by simpa using (by decide : ∀ z : ZMod 2, z * z = z) (v 0)) hM ![x]
  subst hstr; let _ : CommRing R := instCR
  let _ : Ring.CompatibleRing R :=
    @Ring.compatibleRingOfRing R instCR.toAdd instCR.toMul instCR.toNeg instCR.toOne instCR.toZero
  have hchar : ∀ x : R, x + x = 0 := fun x ↦ by simpa using hchar_t x
  have hidem : ∀ x : R, x * x = x := fun x ↦ by simpa using hidem_t x
  have h01 := eq_zero_or_eq_one_of_bool_commRing_si R hchar hidem hSI
  have hab1 : ∀ {a b : R}, a ≠ b → a + b = 1 := fun {a b} hab ↦ by
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
      first | exact (hab rfl).elim | exact zero_add 1 | exact add_zero 1
  refine ⟨⟨fun a c ↦ by simp [boolRingDiscriminatorTerm, hchar a], fun a b c hab ↦ ?_⟩,
    ⟨fun a c ↦ by simp [boolRingDualDiscriminatorTerm, hchar a], fun a b c hab ↦ ?_⟩⟩
  · simp only [boolRingDiscriminatorTerm, Ring.realize_add, Ring.realize_mul, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hab1 hab, one_mul]; rw [add_left_comm, hchar c, add_zero]
  · simp only [boolRingDualDiscriminatorTerm, Ring.realize_add, Ring.realize_mul, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hab1 hab, one_mul]; rw [← add_assoc, hchar a, zero_add]

/-- Positive witness: `classHSP {ZMod 2}` over `Language.ring` is a discriminator variety. -/
theorem isDiscriminatorVariety_classHSP_zmod2 :
    IsDiscriminatorVariety (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) :=
  ⟨isEquationalVariety_classHSP _, boolRingDiscriminatorTerm,
    fun _ hM hSI ↦ (zmod2_si_both_discriminators hM hSI).1⟩

/-- Positive witness: `classHSP {ZMod 2}` over `Language.ring` is a dual discriminator variety. -/
theorem isDualDiscriminatorVariety_classHSP_zmod2 :
    IsDualDiscriminatorVariety (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) :=
  ⟨isEquationalVariety_classHSP _, boolRingDualDiscriminatorTerm,
    fun _ hM hSI ↦ (zmod2_si_both_discriminators hM hSI).2⟩

/-- Positive witness: `classHSP {ZMod 2}` over `Language.ring` is a filtral variety. -/
theorem isFiltralVariety_classHSP_zmod2 :
    IsFiltralVariety (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) :=
  isDiscriminatorVariety_classHSP_zmod2.isFiltralVariety

/-- Positive witness: `classHSP {ZMod 2}` over `Language.ring` satisfies `HasPIP`. -/
theorem hasPIP_classHSP_zmod2 :
    HasPIP (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) :=
  isDiscriminatorVariety_classHSP_zmod2.hasPIP

/-- Positive witness: `classHSP {ZMod 2}` over `Language.ring` satisfies `HasCIP`. -/
theorem hasCIP_classHSP_zmod2 :
    HasCIP (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) :=
  hasPIP_classHSP_zmod2.hasCIP_of_isCongruenceDistributiveClass
    isDiscriminatorVariety_classHSP_zmod2.isCongruenceDistributiveClass

/-- Positive witness: `classHSP {ZMod 2}` admits congruence intersection terms. -/
theorem hasCongruenceIntersectionTerms_classHSP_zmod2 :
    HasCongruenceIntersectionTerms
      (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) :=
  (isEquationalVariety_classHSP _).hasCongruenceIntersectionTerms_of_isCongruenceDistributive_hasPIP
    isDiscriminatorVariety_classHSP_zmod2.isCongruenceDistributiveClass hasPIP_classHSP_zmod2

/-- Negative witness: `classHSP {BoolXor}` over `binLanguage` is not congruence-distributive. -/
theorem not_isCongruenceDistributiveClass_classHSP_boolXor :
    ¬ IsCongruenceDistributiveClass (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) :=
  fun hdist ↦
    let hmem := subset_classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}
      (Set.mem_singleton _)
    not_isCongruenceDistributive_boolXor_prod (hdist _ (prod_mem_classHSP hmem hmem))

/-- Negative witness: `classHSP {BoolXor}` has no system of congruence intersection terms. -/
theorem not_hasCongruenceIntersectionTerms_classHSP_boolXor :
    ¬ HasCongruenceIntersectionTerms
      (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) := fun h ↦
  not_isCongruenceDistributiveClass_classHSP_boolXor
    (IsEquationalVariety.isCongruenceDistributiveClass_of_hasCongruenceIntersectionTerms
      (isEquationalVariety_classHSP _) h)

/-- Negative witness: `classHSP {BoolXor}` over `binLanguage` is not a discriminator variety. -/
theorem not_isDiscriminatorVariety_classHSP_boolXor :
    ¬ IsDiscriminatorVariety (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) :=
  fun h ↦ not_isCongruenceDistributiveClass_classHSP_boolXor h.isCongruenceDistributiveClass

/-- Negative witness: `classHSP {BoolXor}` is not a dual discriminator variety. -/
theorem not_isDualDiscriminatorVariety_classHSP_boolXor :
    ¬ IsDualDiscriminatorVariety (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) :=
  fun h ↦ not_isCongruenceDistributiveClass_classHSP_boolXor h.isCongruenceDistributiveClass

/-- Negative witness: `classHSP {BoolXor}` over `binLanguage` is not a filtral variety. -/
theorem not_isFiltralVariety_classHSP_boolXor :
    ¬ IsFiltralVariety (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) :=
  fun h ↦ not_isCongruenceDistributiveClass_classHSP_boolXor h.isCongruenceDistributiveClass

/-- Algebraic language with a countably infinite family of unary operation symbols `f_n`. -/
def infUnaryLanguage : Language.{0, 0} :=
  ⟨fun k ↦ match k with | 1 => ℕ | _ => Empty, fun _ ↦ Empty⟩

/-- `infUnaryLanguage` has empty relation symbols at every arity and is algebraic. -/
instance instIsAlgebraicInfUnaryLanguage : infUnaryLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Carrier `Fin 3 ⊕ (ℕ × Bool)` witnessing failure of CIP and PIP over `infUnaryLanguage`. -/
abbrev InfUnaryModel : Type := Fin 3 ⊕ (ℕ × Bool)

/-- `infUnaryLanguage`-structure on `InfUnaryModel` sending `0, 2 ↦ (n, false)`, `1 ↦ (n, true)`,
and fixing every `Sum.inr p`. -/
instance instStructureInfUnaryModel : infUnaryLanguage.Structure InfUnaryModel where
  funMap {k} f x := match k, f with
    | 1, n => match x 0 with
      | Sum.inl 0 => Sum.inr (n, false) | Sum.inl 1 => Sum.inr (n, true)
      | Sum.inl 2 => Sum.inr (n, false) | Sum.inr p => Sum.inr p
  RelMap _ _ := False

private lemma not_isCompactElement_infUnaryModel_meet :
    ¬ IsCompactElement
      (Congruence.principal (L := infUnaryLanguage) (Sum.inl 0 : InfUnaryModel) (Sum.inl 1) ⊓
        Congruence.principal (L := infUnaryLanguage) (Sum.inl 2 : InfUnaryModel) (Sum.inl 1)) := by
  intro hθ_comp
  let θ0 := Congruence.principal (L := infUnaryLanguage) (Sum.inl 0 : InfUnaryModel) (Sum.inl 1)
  let θ2 := Congruence.principal (L := infUnaryLanguage) (Sum.inl 2 : InfUnaryModel) (Sum.inl 1)
  let fN (N : ℕ) : InfUnaryModel → InfUnaryModel
    | Sum.inl i => Sum.inl i | Sum.inr (n, b) => Sum.inr (n, if n < N then false else b)
  let mkPairCon (N : ℕ) : infUnaryLanguage.Congruence InfUnaryModel :=
    { toSetoid := ⟨fun x y ↦ fN N x = fN N y, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩
      fun_equiv' := fun {k} f {xs ys} hxy ↦ by match k, f with
        | 1, n =>
          have h0 : fN N (xs 0) = fN N (ys 0) := hxy 0
          cases hx : xs 0 <;> cases hy : ys 0 <;> rw [hx, hy] at h0
          · simp only [fN, Sum.inl.injEq] at h0; subst h0; simp [Structure.funMap, hx, hy]
          · simp [fN] at h0
          · simp [fN] at h0
          · simpa [Structure.funMap, hx, hy] using h0 }
  let gU (u : Fin 3) : InfUnaryModel → InfUnaryModel
    | Sum.inl i => if i = u then Sum.inl 1 else Sum.inl i | Sum.inr (n, _) => Sum.inr (n, false)
  let mkTopCon (u : Fin 3) : infUnaryLanguage.Congruence InfUnaryModel :=
    { toSetoid := ⟨fun x y ↦ gU u x = gU u y, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩
      fun_equiv' := fun {k} f {xs ys} hxy ↦ by match k, f with
        | 1, n =>
          have h0 : gU u (xs 0) = gU u (ys 0) := hxy 0
          cases hx : xs 0 <;> cases hy : ys 0 <;> rw [hx, hy] at h0
          · rename_i i j; fin_cases i <;> fin_cases j <;> simp [Structure.funMap, gU, hx, hy]
          · dsimp only [gU] at h0; split_ifs at h0
          · dsimp only [gU] at h0; split_ifs at h0
          · simpa [Structure.funMap, hx, hy] using h0 }
  have hθ_le : θ0 ⊓ θ2 ≤ ⨆ N : ℕ, mkPairCon N := by
    intro x y ⟨h1, h2⟩
    have h1' : gU 0 x = gU 0 y :=
      (Congruence.principal_le_iff.mpr (show gU 0 (Sum.inl 0) = gU 0 (Sum.inl 1) from rfl) :
        θ0 ≤ mkTopCon 0) h1
    have h2' : gU 2 x = gU 2 y :=
      (Congruence.principal_le_iff.mpr (show gU 2 (Sum.inl 2) = gU 2 (Sum.inl 1) from rfl) :
        θ2 ≤ mkTopCon 2) h2
    cases x <;> cases y
    · rename_i i j; fin_cases i <;> fin_cases j <;> simp [gU] at h1' h2'
      all_goals exact (⨆ N : ℕ, mkPairCon N).refl _
    · dsimp only [gU] at h1'; split_ifs at h1'
    · dsimp only [gU] at h1'; split_ifs at h1'
    · rename_i p q; rcases p with ⟨n, b₁⟩; rcases q with ⟨m, b₂⟩
      simp only [gU, Sum.inr.injEq, Prod.mk.injEq] at h1'; obtain ⟨rfl, _⟩ := h1'
      exact le_iSup mkPairCon (n + 1)
        (show fN (n + 1) (Sum.inr (n, b₁)) = fN (n + 1) (Sum.inr (n, b₂)) by simp [fN])
  have hmono : Monotone mkPairCon := fun N₁ N₂ hle x y hxy ↦ by
    change fN N₁ x = fN N₁ y at hxy; change fN N₂ x = fN N₂ y
    cases x <;> cases y
    · exact hxy
    · simp [fN] at hxy
    · simp [fN] at hxy
    · rename_i p q; rcases p with ⟨n, b₁⟩; rcases q with ⟨m, b₂⟩
      simp only [fN, Sum.inr.injEq, Prod.mk.injEq] at hxy ⊢
      obtain ⟨rfl, hb⟩ := hxy; refine ⟨rfl, ?_⟩
      by_cases h2 : n < N₂
      · simp [h2]
      · have h1 : ¬ n < N₁ := fun h ↦ h2 (lt_of_lt_of_le h hle)
        simpa [h1, h2] using hb
  rw [isCompactElement_iff_le_of_directed_sSup_le] at hθ_comp
  obtain ⟨_, ⟨N, rfl⟩, hleN⟩ := hθ_comp (Set.range mkPairCon) ⟨_, 0, rfl⟩
    (hmono.directed_le.directedOn_range) (by simpa [sSup_range] using hθ_le)
  have hrelN : (θ0 ⊓ θ2) (Sum.inr (N, false)) (Sum.inr (N, true)) :=
    ⟨θ0.fun_equiv (n := 1) (f := N) (x := fun _ ↦ Sum.inl 0) (y := fun _ ↦ Sum.inl 1)
        (fun _ ↦ Congruence.self_principal _ _),
     θ2.fun_equiv (n := 1) (f := N) (x := fun _ ↦ Sum.inl 2) (y := fun _ ↦ Sum.inl 1)
        (fun _ ↦ Congruence.self_principal _ _)⟩
  have hEq : fN N (Sum.inr (N, false)) = fN N (Sum.inr (N, true)) := hleN hrelN
  simp [fN] at hEq

/-- Negative witness: `InfUnaryModel` over `infUnaryLanguage` fails `HasCIPOn`. -/
theorem not_hasCIPOn_infUnaryModel : ¬ HasCIPOn infUnaryLanguage InfUnaryModel := fun hcip ↦
  not_isCompactElement_infUnaryModel_meet
    (hcip _ _ (Congruence.isCompactElement_principal _ _)
      (Congruence.isCompactElement_principal _ _))

/-- Negative witness: `InfUnaryModel` over `infUnaryLanguage` fails `HasPIPOn`. -/
theorem not_hasPIPOn_infUnaryModel : ¬ HasPIPOn infUnaryLanguage InfUnaryModel := fun hpip ↦ by
  obtain ⟨u, v, huv⟩ := hpip (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inl 1)
  exact not_isCompactElement_infUnaryModel_meet
    (huv ▸ Congruence.isCompactElement_principal u v)

/-- Negative witness: `{InfUnaryModel}` over `infUnaryLanguage` fails `HasCIP`. -/
theorem not_hasCIP_infUnaryModel :
    ¬ HasCIP {Bundled.of (c := infUnaryLanguage.Structure) InfUnaryModel} :=
  fun h ↦ not_hasCIPOn_infUnaryModel (h _ (Set.mem_singleton _))

/-- Negative witness: `{InfUnaryModel}` over `infUnaryLanguage` fails `HasPIP`. -/
theorem not_hasPIP_infUnaryModel :
    ¬ HasPIP {Bundled.of (c := infUnaryLanguage.Structure) InfUnaryModel} :=
  fun h ↦ not_hasPIPOn_infUnaryModel (h _ (Set.mem_singleton _))

end SeparationWitnesses

end FirstOrder.Language
