module

public import PaperLib.Algebra.Universal.DuallyBrouwerian
public import PaperLib.Algebra.Universal.Polynomial

import PaperLib.Algebra.Universal.Modularity.Maltsev

/-!
# Equationally Definable Principal Congruences and the Köhler–Pigozzi and Blok–Pigozzi Theorems

Compact congruence pushforwards (`CompactCongruence.map`), surjective descent of
`IsDuallyBrouwerian`, uniform and pointwise equationally definable principal congruences
(`DefinesPrincipalCongruencesOn`, `DefinesPrincipalCongruences`, `HasEDPC`, `HasPointwiseEDPC`) and
their equivalence on varieties, the Köhler–Pigozzi dual Brouwerian characterization with the
principal difference join formula and subalgebra monotonicity, the Blok–Pigozzi variety
distributivity theorem, and `ZMod 2` vs. `BoolXor` separation witnesses.

## Main declarations

- `FirstOrder.Language.Congruence.isCompactElement_map`,
  `FirstOrder.Language.CompactCongruence.map`,
  `FirstOrder.Language.CompactCongruence.isDuallyBrouwerian_of_surjective`,
  `FirstOrder.Language.CompactCongruence.map_dualDiff_of_surjective`.
- `FirstOrder.Language.DefinesPrincipalCongruencesOn`,
  `FirstOrder.Language.DefinesPrincipalCongruences`, `FirstOrder.Language.HasEDPC`,
  `FirstOrder.Language.HasPointwiseEDPC`, `FirstOrder.Language.hasEDPC_iff_exists`,
  `FirstOrder.Language.hasEDPC_classHSP_iff_hasPointwiseEDPC`,
  `FirstOrder.Language.IsEquationalVariety.hasEDPC_iff_hasPointwiseEDPC`.
- `FirstOrder.Language.IsEquationalVariety.coe_dualDiff_principal`,
  `FirstOrder.Language.IsEquationalVariety.map_dualDiff_principal`,
  `FirstOrder.Language.IsEquationalVariety.coe_dualDiff_principal_le_restrict`,
  `FirstOrder.Language.hasEDPC_classHSP_iff_isDuallyBrouwerian_freeAlgebra`,
  `FirstOrder.Language.hasEDPC_classHSP_iff_forall_isDuallyBrouwerian`,
  `FirstOrder.Language.IsEquationalVariety.hasEDPC_tfae`,
  `FirstOrder.Language.HasEDPC.isDistribLattice_congruence_of_mem_classHSP`,
  `FirstOrder.Language.IsEquationalVariety.isDistribLattice_congruence_of_hasEDPC`.
- `FirstOrder.Language.boolRingEDPCLHS`, `FirstOrder.Language.boolRingEDPCRHS`,
  `FirstOrder.Language.definesPrincipalCongruences_classHSP_zmod2`,
  `FirstOrder.Language.hasEDPC_classHSP_zmod2`,
  `FirstOrder.Language.not_isDuallyBrouwerian_compactCongruence_boolXor_prod`,
  `FirstOrder.Language.not_hasEDPC_classHSP_boolXor`.
-/

@[expose] public section

universe u v w w'

open CategoryTheory (Bundled)
open PaperLib (IsDistribLattice IsDuallyBrouwerian dualDiff dualDiff_unique le_sup_dualDiff
  dualDiff_eq_bot_iff eq_dualDiff_iff)
open PaperLib.FirstOrder.Language (CompactCongruence)

namespace FirstOrder.Language
/-! ### Compact Congruence Pushforwards and Surjective Descent of Dual Brouwerianity -/

namespace Congruence
section CompactMap
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
/-- Pushing forward a compact congruence `c` along `φ : M →[L] N` preserves compactness. -/
theorem isCompactElement_map {c : L.Congruence M} (hc : IsCompactElement c) (φ : M →[L] N) :
    IsCompactElement (c.map φ) := by
  obtain ⟨F, rfl⟩ := isCompactElement_iff_exists_finset.mp hc
  rw [map_conGenSet]; exact isCompactElement_conGenSet_of_finite (F.finite_toSet.image _)
end CompactMap
end Congruence
namespace CompactCongruence
section Map
open PaperLib.FirstOrder.Language.CompactCongruence
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
/-- Coercing `Finset.univ.sup g` over `[Fintype ι]` to `L.Congruence M` equals `⨆ i, g i`. -/
theorem coe_finsetUniv_sup_eq_iSup {ι : Type*} [Fintype ι] (g : ι → CompactCongruence L M) :
    ((Finset.univ.sup g : CompactCongruence L M) : L.Congruence M) =
      ⨆ i : ι, (g i : L.Congruence M) := by
  rw [coe_finsetSup]
  exact le_antisymm (Finset.sup_le fun i _ ↦ le_iSup (fun j : ι ↦ (g j : L.Congruence M)) i)
    (iSup_le fun i ↦ Finset.le_sup (f := fun j : ι ↦ (g j : L.Congruence M)) (Finset.mem_univ i))

/-- Every `θ : CompactCongruence L M` is a `Fin k`-indexed supremum of principal congruences. -/
theorem exists_fin_eq_sup_principal (θ : CompactCongruence L M) :
    ∃ (k : ℕ) (a b : Fin k → M), θ = Finset.univ.sup fun i : Fin k ↦ principal (a i) (b i) := by
  classical
  obtain ⟨F, rfl⟩ := exists_finset_eq_sup_principal θ
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun i ↦ (e i).val.1, fun i ↦ (e i).val.2, le_antisymm
      (Finset.sup_le fun p hp ↦ ?_)
    (Finset.sup_le fun i _ ↦ Finset.le_sup (f := fun p : M × M ↦ principal p.1 p.2) (e i).property)⟩
  let i : Fin F.card := e.symm ⟨p, hp⟩
  have hi : (e i).val = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩); rw [← hi]
  exact Finset.le_sup (f :=
      fun j : Fin F.card ↦ principal (e j).val.1 (e j).val.2) (Finset.mem_univ i)

/-- Covariant pushforward `map φ θ : CompactCongruence L N` along `φ : M →[L] N`. -/
def map (φ : M →[L] N) (θ : CompactCongruence L M) : CompactCongruence L N :=
  ⟨(θ : L.Congruence M).map φ, Congruence.isCompactElement_map θ.coe_isCompactElement φ⟩

/-- Definitional unfolding of `CompactCongruence.map φ θ`. -/
theorem map_def (φ : M →[L] N) (θ : CompactCongruence L M) :
    map φ θ = ⟨(θ : L.Congruence M).map φ, Congruence.isCompactElement_map θ.property φ⟩ := rfl

/-- Underlying congruence of `map φ θ` is `(θ : L.Congruence M).map φ`. -/
@[simp, norm_cast, grind =] theorem coe_map (φ : M →[L] N) (θ : CompactCongruence L M) :
    ((map φ θ : CompactCongruence L N) : L.Congruence N) = (θ : L.Congruence M).map φ := rfl

/-- Pushing forward `⊥ : CompactCongruence L M` along `φ` yields `⊥`. -/
@[simp] theorem map_bot (φ : M →[L] N) : map φ (⊥ : CompactCongruence L M) = ⊥ :=
  ext (Congruence.map_bot φ)

/-- `CompactCongruence.map φ` preserves binary joins `⊔`. -/
@[simp] theorem map_sup (φ : M →[L] N) (θ₁ θ₂ : CompactCongruence L M) :
    map φ (θ₁ ⊔ θ₂) = map φ θ₁ ⊔ map φ θ₂ := ext (Congruence.map_sup φ θ₁ θ₂)

/-- `CompactCongruence.map φ` commutes with finitary `Finset.sup` joins. -/
@[simp] theorem map_finsetSup {ι : Type*} (φ : M →[L] N) (s : Finset ι)
    (g : ι → CompactCongruence L M) : map φ (s.sup g) = s.sup fun i ↦ map φ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => rw [Finset.sup_insert, map_sup, ih, Finset.sup_insert]

/-- Pushing forward `principal a b` along `φ` yields `principal (φ a) (φ b)`. -/
@[simp] theorem map_principal (φ : M →[L] N) (a b : M) :
    map φ (principal a b) = principal (φ a) (φ b) := ext (Congruence.map_principal φ a b)

/-- `CompactCongruence.map φ` is monotone with respect to compact congruence inclusion. -/
theorem map_mono (φ : M →[L] N) : Monotone (map φ) := fun _ _ h ↦ Congruence.map_mono φ h

/-- If `φ : M →[L] N` is surjective, then `CompactCongruence.map φ` is surjective. -/
theorem surjective_map_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ) :
    Function.Surjective (map φ) := fun ξ ↦ by
  obtain ⟨k, u, v, rfl⟩ := exists_fin_eq_sup_principal ξ
  choose a ha using fun i : Fin k ↦ hφ (u i); choose b hb using fun i : Fin k ↦ hφ (v i)
  refine ⟨Finset.univ.sup fun i : Fin k ↦ principal (a i) (b i), ?_⟩
  rw [map_finsetSup]; exact Finset.sup_congr rfl fun i _ ↦ by rw [map_principal, ha i, hb i]

private lemma map_dualDiff_le_iff_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ)
    [IsDuallyBrouwerian (CompactCongruence L M)] (θ ψ : CompactCongruence L M)
    (χ : CompactCongruence L N) : map φ (dualDiff θ ψ) ≤ χ ↔ map φ θ ≤ map φ ψ ⊔ χ := by
  rw [← coe_le_coe, ← coe_le_coe, coe_map, coe_sup, coe_map, coe_map, Congruence.map_le_iff,
    dualDiff_le_iff_congruence]
  have hsup : ((ψ : L.Congruence M) ⊔ (χ : L.Congruence N).comap φ).map φ =
      (ψ : L.Congruence M).map φ ⊔ (χ : L.Congruence N) := by
    rw [Congruence.map_sup, Congruence.map_comap_of_surjective hφ]
  rw [← Congruence.comap_map_of_surjective_of_ker_le hφ
    ((Congruence.ker_le_comap φ (χ : L.Congruence N)).trans le_sup_right), hsup,
    ← Congruence.map_le_iff]

/-- **Surjective Descent of Dual Brouwerianity**: if `φ : M →[L] N` is surjective and
`CompactCongruence L M` is dually Brouwerian, then `CompactCongruence L N` is dually Brouwerian. -/
theorem isDuallyBrouwerian_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ)
    [IsDuallyBrouwerian (CompactCongruence L M)] : IsDuallyBrouwerian (CompactCongruence L N) where
  exists_dualDiff θN ψN := by
    obtain ⟨θ, rfl⟩ := surjective_map_of_surjective hφ θN
    obtain ⟨ψ, rfl⟩ := surjective_map_of_surjective hφ ψN
    exact ⟨map φ (dualDiff θ ψ), map_dualDiff_le_iff_of_surjective hφ θ ψ⟩

/-- Along any surjective `φ : M →[L] N`, `CompactCongruence.map φ` commutes with `dualDiff`. -/
theorem map_dualDiff_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ)
    [IsDuallyBrouwerian (CompactCongruence L M)] [IsDuallyBrouwerian (CompactCongruence L N)]
    (θ ψ : CompactCongruence L M) : map φ (dualDiff θ ψ) = dualDiff (map φ θ) (map φ ψ) :=
  dualDiff_unique (map_dualDiff_le_iff_of_surjective hφ θ ψ)
end Map
end CompactCongruence
/-! ### Equationally Definable Principal Congruences (Uniform and Pointwise) -/

section EDPCDefinitions
/-- Compatibility of `4`-ary syntactic term evaluation with any `L`-homomorphism class map `φ`. -/
theorem HomClass.realize_term_fin4 {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [HomClass L F M N] (φ : F)
    (t : L.Term (Fin 4)) (a b c d : M) :
    t.realize ![φ a, φ b, φ c, φ d] = φ (t.realize ![a, b, c, d]) := by
  have hcomp : (![φ a, φ b, φ c, φ d] : Fin 4 → N) = φ ∘ ![a, b, c, d] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp, HomClass.realize_term]

/-- An `n`-tuple of pairs `(p, q)` of `4`-ary `L`-terms *defines principal congruences* on `M` if
`Congruence.principal a b c d ↔ ∀ i, (p i).realize ![a, b, c, d] = (q i).realize ![a, b, c, d]`. -/
def DefinesPrincipalCongruencesOn (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ}
    (p q : Fin n → L.Term (Fin 4)) : Prop :=
  ∀ a b c d : M, Congruence.principal (L := L) a b c d ↔
    ∀ i : Fin n, (p i).realize ![a, b, c, d] = (q i).realize ![a, b, c, d]

/-- Definitional unfolding of `DefinesPrincipalCongruencesOn L M p q`. -/
theorem definesPrincipalCongruencesOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (p q : Fin n → L.Term (Fin 4)) :
    DefinesPrincipalCongruencesOn L M p q = (∀ a b c d : M, Congruence.principal (L := L) a b c d ↔
      ∀ i : Fin n, (p i).realize ![a, b, c, d] = (q i).realize ![a, b, c, d]) := rfl

/-- Pointwise equational characterization of `DefinesPrincipalCongruencesOn L M p q`. -/
@[simp, grind =] theorem definesPrincipalCongruencesOn_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {n : ℕ} {p q : Fin n → L.Term (Fin 4)} :
    DefinesPrincipalCongruencesOn L M p q ↔ ∀ a b c d : M, Congruence.principal (L := L) a b c d ↔
      ∀ i : Fin n, (p i).realize ![a, b, c, d] = (q i).realize ![a, b, c, d] := Iff.rfl
section SingleStructure
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
/-- Right-diagonal reflexivity identity: `p i` and `q i` agree on `![a, b, c, c]`. -/
theorem DefinesPrincipalCongruencesOn.realize_diag_right {n : ℕ} {p q : Fin n → L.Term (Fin 4)}
    (h : DefinesPrincipalCongruencesOn L M p q) (a b c : M) (i : Fin n) :
    (p i).realize ![a, b, c, c] = (q i).realize ![a, b, c, c] :=
  (definesPrincipalCongruencesOn_iff.mp h a b c c).mp ((Congruence.principal a b).refl c) i

/-- Left-diagonal equality reflection: agreement at `![a, a, c, d]` for all `i` implies `c = d`. -/
theorem DefinesPrincipalCongruencesOn.eq_of_realize_diag_left {n : ℕ}
    {p q : Fin n → L.Term (Fin 4)} (h : DefinesPrincipalCongruencesOn L M p q) {a c d : M}
    (heq : ∀ i : Fin n, (p i).realize ![a, a, c, d] = (q i).realize ![a, a, c, d]) : c = d := by
  have hrel := (definesPrincipalCongruencesOn_iff.mp h a a c d).mpr heq
  rwa [Congruence.principal_self, Congruence.bot_rel] at hrel

/-- On a `Nontrivial` `L`-structure `M`, any system defining principal congruences has `0 < n`. -/
theorem DefinesPrincipalCongruencesOn.pos_of_nontrivial [Nontrivial M] {n : ℕ}
    {p q : Fin n → L.Term (Fin 4)} (h : DefinesPrincipalCongruencesOn L M p q) : 0 < n := by
  obtain ⟨c, d, hcd⟩ := exists_pair_ne M; by_contra hn
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
  exact hcd (h.eq_of_realize_diag_left (a := c) fun i ↦ i.elim0)

/-- On a `Subsingleton` `L`-structure `M`, `x₂ ≈ x₂` defines principal congruences on `M`. -/
theorem definesPrincipalCongruencesOn_var2_of_subsingleton [Subsingleton M] :
    DefinesPrincipalCongruencesOn L M (fun _ : Fin 1 ↦ (Term.var 2 : L.Term (Fin 4)))
      (fun _ : Fin 1 ↦ (Term.var 2 : L.Term (Fin 4))) :=
  definesPrincipalCongruencesOn_iff.mpr fun a b c d ↦
    ⟨fun _ _ ↦ rfl, fun _ ↦ Subsingleton.elim c d ▸ (Congruence.principal a b).refl c⟩
end SingleStructure
section ClassDefinitions
variable {L : Language.{u, v}}
/-- `(p, q)` *defines principal congruences across* `K` if it defines them on every `M ∈ K`. -/
def DefinesPrincipalCongruences (K : Set (Bundled.{w} L.Structure)) {n : ℕ}
    (p q : Fin n → L.Term (Fin 4)) : Prop := ∀ M ∈ K, DefinesPrincipalCongruencesOn L M p q

/-- Definitional unfolding of `DefinesPrincipalCongruences K p q`. -/
theorem definesPrincipalCongruences_def (K : Set (Bundled.{w} L.Structure)) {n : ℕ}
    (p q : Fin n → L.Term (Fin 4)) :
    DefinesPrincipalCongruences K p q = ∀ M ∈ K, DefinesPrincipalCongruencesOn L M p q := rfl

/-- Pointwise characterization of `DefinesPrincipalCongruences K p q` across members `M ∈ K`. -/
@[simp, grind =] theorem definesPrincipalCongruences_iff {K : Set (Bundled.{w} L.Structure)}
    {n : ℕ} {p q : Fin n → L.Term (Fin 4)} :
    DefinesPrincipalCongruences K p q ↔ ∀ M ∈ K, DefinesPrincipalCongruencesOn L M p q := Iff.rfl

/-- `DefinesPrincipalCongruences` reverses class inclusion `K₁ ⊆ K₂`. -/
theorem DefinesPrincipalCongruences.anti {K₁ K₂ : Set (Bundled.{w} L.Structure)} (hK : K₁ ⊆ K₂)
    {n : ℕ} {p q : Fin n → L.Term (Fin 4)} (h : DefinesPrincipalCongruences K₂ p q) :
    DefinesPrincipalCongruences K₁ p q := fun M hM ↦ h M (hK hM)

/-- `K` has *(uniform) equationally definable principal congruences* (`HasEDPC`) if some system
`p, q : Fin n → L.Term (Fin 4)` of length `n > 0` defines principal congruences across `K`. -/
def HasEDPC (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ n > 0, ∃ p q : Fin n → L.Term (Fin 4), DefinesPrincipalCongruences K p q

/-- Definitional unfolding of `HasEDPC K`. -/
theorem hasEDPC_def (K : Set (Bundled.{w} L.Structure)) :
    HasEDPC K = ∃ n > 0, ∃ p q : Fin n → L.Term (Fin 4), DefinesPrincipalCongruences K p q := rfl

/-- Existential characterization of `HasEDPC K`. -/
@[simp, grind =] theorem hasEDPC_iff {K : Set (Bundled.{w} L.Structure)} : HasEDPC K ↔
    ∃ n > 0, ∃ p q : Fin n → L.Term (Fin 4), DefinesPrincipalCongruences K p q := Iff.rfl

/-- **Unrestricted-Length Bridge**: `HasEDPC K` (with `n > 0`) holds iff some `n : ℕ` (allowing
`n = 0`) and `p, q : Fin n → L.Term (Fin 4)` define principal congruences across `K`. -/
theorem hasEDPC_iff_exists {K : Set (Bundled.{w} L.Structure)} :
    HasEDPC K ↔ ∃ (n : ℕ) (p q : Fin n → L.Term (Fin 4)), DefinesPrincipalCongruences K p q := by
  refine ⟨fun ⟨n, _, p, q, hpq⟩ ↦ ⟨n, p, q, hpq⟩, fun ⟨n, p, q, hpq⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, Nat.one_pos, fun _ ↦ Term.var 2, fun _ ↦ Term.var 2, fun M hM ↦ ?_⟩
    have : Subsingleton M :=
      ⟨fun x y ↦ (hpq M hM).eq_of_realize_diag_left (a := x) fun i ↦ i.elim0⟩
    exact definesPrincipalCongruencesOn_var2_of_subsingleton
  · exact ⟨n, hn, p, q, hpq⟩

/-- `HasEDPC` reverses class inclusion `K₁ ⊆ K₂`. -/
theorem HasEDPC.anti {K₁ K₂ : Set (Bundled.{w} L.Structure)} (hK : K₁ ⊆ K₂) (h : HasEDPC K₂) :
    HasEDPC K₁ := let ⟨n, hn, p, q, hpq⟩ := h; ⟨n, hn, p, q, hpq.anti hK⟩

/-- `K` has *pointwise equationally definable principal congruences* (`HasPointwiseEDPC`) if every
`M ∈ K` admits `n > 0` and `p, q : Fin n → L.Term (Fin 4)` defining principal congruences on `M`. -/
def HasPointwiseEDPC (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ M ∈ K, ∃ n > 0, ∃ p q : Fin n → L.Term (Fin 4), DefinesPrincipalCongruencesOn L M p q

/-- Definitional unfolding of `HasPointwiseEDPC K`. -/
theorem hasPointwiseEDPC_def (K : Set (Bundled.{w} L.Structure)) : HasPointwiseEDPC K =
    (∀ M ∈ K, ∃ n > 0, ∃ p q : Fin n → L.Term (Fin 4), DefinesPrincipalCongruencesOn L M p q) := rfl

/-- Pointwise characterization of `HasPointwiseEDPC K` across members `M ∈ K`. -/
@[simp, grind =] theorem hasPointwiseEDPC_iff {K : Set (Bundled.{w} L.Structure)} :
    HasPointwiseEDPC K ↔ ∀ M ∈ K, ∃ n > 0, ∃ p q : Fin n → L.Term (Fin 4),
      DefinesPrincipalCongruencesOn L M p q := Iff.rfl

/-- Uniform `HasEDPC K` implies `HasPointwiseEDPC K` on every class `K`. -/
theorem HasEDPC.hasPointwiseEDPC {K : Set (Bundled.{w} L.Structure)} (h : HasEDPC K) :
    HasPointwiseEDPC K := let ⟨n, hn, p, q, hpq⟩ := h; fun M hM ↦ ⟨n, hn, p, q, hpq M hM⟩
end ClassDefinitions
end EDPCDefinitions
/-! ### Equivalence of Uniform and Pointwise EDPC on Varieties -/

section UniformPointwiseEquivalence
variable {L : Language.{u, v}}
private lemma satisfiesEquation_of_mem_classHSP {K : Set (Bundled.{w} L.Structure)}
    {M : Bundled.{w} L.Structure} (hM : M ∈ classHSP K) {α : Type*}
    {t₁ t₂ : L.Term α} (ht : equationalCongruence K α t₁ t₂) : SatisfiesEquation M t₁ t₂ :=
  (mem_modelsFinEquations_finEquationalTheory_iff.mp
    (classHSP_subset_modelsFinEquations_finEquationalTheory K hM)) α t₁ t₂ ht

private def principalDiffCandidate {M : Type w} [L.Structure M] {n : ℕ}
    (p q : Fin n → L.Term (Fin 4)) (c d a b : M) : CompactCongruence L M :=
  Finset.univ.sup fun i : Fin n ↦
    CompactCongruence.principal ((p i).realize ![a, b, c, d]) ((q i).realize ![a, b, c, d])

private lemma coe_principalDiffCandidate {M : Type w} [L.Structure M] {n : ℕ}
    (p q : Fin n → L.Term (Fin 4)) (c d a b : M) :
    ((principalDiffCandidate p q c d a b : CompactCongruence L M) : L.Congruence M) =
      ⨆ i : Fin n, Congruence.principal (L := L)
        ((p i).realize ![a, b, c, d]) ((q i).realize ![a, b, c, d]) := by
  rw [principalDiffCandidate, CompactCongruence.coe_finsetUniv_sup_eq_iSup]; rfl

private lemma principalDiffCandidate_le_ker_iff {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] {n : ℕ} {p q : Fin n → L.Term (Fin 4)} (φ : M →[L] N) (c d a b : M) :
    ((principalDiffCandidate p q c d a b : CompactCongruence L M) : L.Congruence M) ≤
      Congruence.ker φ ↔ ∀ r : Fin n,
        (p r).realize ![φ a, φ b, φ c, φ d] = (q r).realize ![φ a, φ b, φ c, φ d] := by
  rw [coe_principalDiffCandidate, iSup_le_iff]; exact forall_congr' fun r ↦ by
    rw [Congruence.principal_le_iff, Congruence.ker_rel,
      HomClass.realize_term_fin4 φ, HomClass.realize_term_fin4 φ]

/-- **Equivalence of Uniform and Pointwise EDPC on Varieties**: over an algebraic language `L`, a
variety `classHSP K` has uniform `HasEDPC` iff it has pointwise `HasPointwiseEDPC`. -/
theorem hasEDPC_classHSP_iff_hasPointwiseEDPC [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) :
    HasEDPC (classHSP K) ↔ HasPointwiseEDPC (classHSP K) := by
  refine ⟨HasEDPC.hasPointwiseEDPC, fun hpw ↦ ?_⟩
  classical
  let VN : Type (max u w) := ULift.{max u w} ℕ; let FN : Type (max u w) := FreeAlgebra K VN
  let g (r : ℕ) : FN := FreeAlgebra.iot K VN ⟨r⟩; let Q := ∀ χ : L.Congruence FN, χ.Quotient
  obtain ⟨n, hn, p, q, hQ⟩ := hpw (Bundled.of (c := L.Structure) Q)
    (pi_mem_classHSP fun χ ↦ quotient_mem_classHSP (freeAlgebra_mem_classHSP K VN) χ)
  let proj (χ : L.Congruence FN) : Q →[L] χ.Quotient :=
    Hom.proj L (fun χ' : L.Congruence FN ↦ χ'.Quotient) χ; let o : Q := fun χ ↦ χ.quotMk (g 0)
  have hdiag : ∀ (χ : L.Congruence FN) (i : Fin n),
      (p i).realize ![o χ, o χ, o χ, o χ] = (q i).realize ![o χ, o χ, o χ, o χ] := fun χ i ↦ by
    have hd := congrArg (proj χ) (hQ.realize_diag_right o o o i)
    rwa [← HomClass.realize_term_fin4 (proj χ), ← HomClass.realize_term_fin4 (proj χ)] at hd
  let upd (χ₀ : L.Congruence FN) (w : FN) : Q := fun χ ↦ if h : χ = χ₀ then h ▸ χ₀.quotMk w else o χ
  have hupd_self (χ₀ : L.Congruence FN) (w : FN) : proj χ₀ (upd χ₀ w) = χ₀.quotMk w := by
    change upd χ₀ w χ₀ = χ₀.quotMk w; simp only [upd, dite_true]
  have hupd_cg : ∀ {χ₀ : L.Congruence FN} {x₀ x₁ u v : FN},
      ((principalDiffCandidate p q u v x₀ x₁ : CompactCongruence L FN) : L.Congruence FN) ≤ χ₀ →
      Congruence.principal (L := L) (upd χ₀ x₀) (upd χ₀ x₁) (upd χ₀ u) (upd χ₀ v) :=
    fun {χ₀ x₀ x₁ u v} hle ↦ (definesPrincipalCongruencesOn_iff.mp hQ _ _ _ _).mpr fun r ↦
      funext fun χ ↦ by
        change proj χ ((p r).realize _) = proj χ ((q r).realize _)
        rw [← HomClass.realize_term_fin4 (proj χ), ← HomClass.realize_term_fin4 (proj χ)]
        by_cases hχ : χ = χ₀
        · subst hχ; rw [hupd_self, hupd_self, hupd_self, hupd_self]
          exact ((principalDiffCandidate_le_ker_iff χ.quotMk u v x₀ x₁).mp
            (hle.trans_eq χ.ker_quotMk.symm)) r
        · change (p r).realize ![upd χ₀ x₀ χ, upd χ₀ x₁ χ, upd χ₀ u χ, upd χ₀ v χ] =
            (q r).realize ![upd χ₀ x₀ χ, upd χ₀ x₁ χ, upd χ₀ u χ, upd χ₀ v χ]
          simp only [upd, hχ, dite_false]; exact hdiag χ r
  have hrefl : ∀ i : Fin n,
      (p i).realize ![g 0, g 1, g 2, g 2] = (q i).realize ![g 0, g 1, g 2, g 2] := fun i ↦ by
    have hd := congrArg (proj ⊥) (hQ.realize_diag_right (upd ⊥ (g 0)) (upd ⊥ (g 1)) (upd ⊥ (g 2)) i)
    rwa [← HomClass.realize_term_fin4 (proj ⊥), ← HomClass.realize_term_fin4 (proj ⊥), hupd_self,
      hupd_self, hupd_self, HomClass.realize_term_fin4 (⊥ : L.Congruence FN).quotMk,
      HomClass.realize_term_fin4 (⊥ : L.Congruence FN).quotMk, Congruence.quotMk_eq_iff,
      Congruence.bot_rel] at hd
  let wStep : ∀ {k : ℕ}, L.Term (Unit ⊕ Fin k) → Bool → FN := fun {k} t d ↦
    FreeAlgebra.quotMk K VN
      (t.relabel (Sum.elim (fun _ ↦ ULift.up (if d then 1 else 0)) (fun j ↦ ULift.up (j.val + 2))))
  have hstep : ∀ {k : ℕ} (t : L.Term (Unit ⊕ Fin k)) (b₀ : Bool) (i : Fin n),
      (p i).realize ![g 0, g 1, wStep t b₀, wStep t (!b₀)] =
        (q i).realize ![g 0, g 1, wStep t b₀, wStep t (!b₀)] := fun {k} t b₀ i ↦ by
    let polyQ (x : Q) : Q := t.realize (Sum.elim (fun _ ↦ x) fun r ↦ upd ⊥ (g (r.val + 2)))
    have hpoly : IsUnaryPolyOp L polyQ := isUnaryPolyOp_iff_exists_term.mpr ⟨k, t, _, fun _ ↦ rfl⟩
    let pt : Bool → Q := fun d ↦ if d then upd ⊥ (g 1) else upd ⊥ (g 0)
    have hsrc : Congruence.principal (L := L) (upd ⊥ (g 0)) (upd ⊥ (g 1)) (pt b₀) (pt (!b₀)) := by
      cases b₀; exacts [Congruence.self_principal _ _,
        (Congruence.principal _ _).symm (Congruence.self_principal _ _)]
    have hcoord := congrArg (proj ⊥) ((definesPrincipalCongruencesOn_iff.mp hQ
      (upd ⊥ (g 0)) (upd ⊥ (g 1)) (polyQ (pt b₀)) (polyQ (pt (!b₀)))).mp
      (hpoly.congr_congruence _ hsrc) i)
    have hreal : ∀ d : Bool, proj ⊥ (polyQ (pt d)) = (⊥ : L.Congruence FN).quotMk (wStep t d) := by
      intro d; dsimp only [wStep]; rw [← FreeAlgebra.realize_iot, Term.realize_relabel,
        ← HomClass.realize_term (⊥ : L.Congruence FN).quotMk (t := t),
        ← HomClass.realize_term (proj ⊥) (t := t)]
      exact congrArg t.realize (funext fun x ↦ by
        cases x with | inl _ => cases d <;> exact hupd_self ⊥ _ | inr _ => exact hupd_self ⊥ _)
    rwa [← HomClass.realize_term_fin4 (proj ⊥), ← HomClass.realize_term_fin4 (proj ⊥), hupd_self,
      hupd_self, hreal b₀, hreal (!b₀), HomClass.realize_term_fin4 (⊥ : L.Congruence FN).quotMk,
      HomClass.realize_term_fin4 (⊥ : L.Congruence FN).quotMk, Congruence.quotMk_eq_iff,
      Congruence.bot_rel] at hcoord
  let ψ₀ : L.Congruence FN := ((principalDiffCandidate p q (g 2) (g 3) (g 0) (g 1) ⊔
    principalDiffCandidate p q (g 3) (g 4) (g 0) (g 1) : CompactCongruence L FN) : L.Congruence FN)
  have htrans : ((principalDiffCandidate p q (g 2) (g 4) (g 0) (g 1) : CompactCongruence L FN) :
      L.Congruence FN) ≤ ψ₀ := by
    rw [← ψ₀.ker_quotMk, principalDiffCandidate_le_ker_iff]; intro i
    have hcoord := congrArg (proj ψ₀) ((definesPrincipalCongruencesOn_iff.mp hQ _ _ _ _).mp
      ((Congruence.principal _ _).trans (hupd_cg (χ₀ := ψ₀) (u := g 2) (v := g 3) le_sup_left)
        (hupd_cg (χ₀ := ψ₀) (u := g 3) (v := g 4) le_sup_right)) i)
    rwa [← HomClass.realize_term_fin4 (proj ψ₀), ← HomClass.realize_term_fin4 (proj ψ₀),
      hupd_self, hupd_self, hupd_self, hupd_self] at hcoord
  let θ₀ : L.Congruence FN := principalDiffCandidate p q (g 2) (g 3) (g 0) (g 1)
  have hrev : (Congruence.principal (L := L) (g 0) (g 1) ⊔ θ₀) (g 2) (g 3) := by
    have hproj := Congruence.rel_map_of_rel (φ := proj θ₀)
      (hupd_cg (χ₀ := θ₀) (x₀ := g 0) (x₁ := g 1) (u := g 2) (v := g 3) le_rfl)
    rw [Congruence.map_principal, hupd_self, hupd_self, hupd_self, hupd_self,
      ← Congruence.map_principal] at hproj
    have hcomap : ((Congruence.principal (L := L) (g 0) (g 1)).map θ₀.quotMk).comap θ₀.quotMk
        (g 2) (g 3) := hproj
    rwa [Congruence.comap_map_of_surjective θ₀.quotMk_surjective, θ₀.ker_quotMk] at hcomap
  refine ⟨n, hn, p, q, fun M hM ↦ definesPrincipalCongruencesOn_iff.mpr fun a b c d ↦ ?_⟩
  have hSatN : ∀ ⦃t₁ t₂ : L.Term VN⦄, equationalCongruence K VN t₁ t₂ → SatisfiesEquation M t₁ t₂ :=
    fun _ _ ht ↦ satisfiesEquation_of_mem_classHSP hM ht
  refine ⟨fun hcd ↦ ?_, fun heq ↦ ?_⟩
  · let Req : M → M → Prop :=
      fun u v ↦ ∀ i : Fin n, (p i).realize ![a, b, u, v] = (q i).realize ![a, b, u, v]
    have hReq_refl : ∀ u : M, Req u u := fun u i ↦ by
      let φ : FN →[L] M := FreeAlgebra.lift hSatN fun r ↦
        match r.down with | 0 => a | 1 => b | _ => u; have hid := congrArg φ (hrefl i)
      rwa [← HomClass.realize_term_fin4 φ, ← HomClass.realize_term_fin4 φ,
        FreeAlgebra.lift_iot, FreeAlgebra.lift_iot, FreeAlgebra.lift_iot] at hid
    have hReq_trans : ∀ {u v x : M}, Req u v → Req v x → Req u x := fun {u v x} huv hvx ↦ by
      let φ : FN →[L] M := FreeAlgebra.lift hSatN fun r ↦
        match r.down with | 0 => a | 1 => b | 2 => u | 3 => v | _ => x
      have hψ_ker : ψ₀ ≤ Congruence.ker φ :=
        sup_le ((principalDiffCandidate_le_ker_iff φ (g 2) (g 3) (g 0) (g 1)).mpr huv)
          ((principalDiffCandidate_le_ker_iff φ (g 3) (g 4) (g 0) (g 1)).mpr hvx)
      exact (principalDiffCandidate_le_ker_iff φ (g 2) (g 4) (g 0) (g 1)).mp (htrans.trans hψ_ker)
    have hReq_step : ∀ {u v : M},
        Congruence.MalcevStep L (fun x y ↦ x = a ∧ y = b) u v → Req u v := by
      rintro u v ⟨fM, x', y', hfM, hxy, rfl, rfl⟩ i
      obtain ⟨k, t, uM, htu⟩ := isUnaryPolyOp_iff_exists_term.mp hfM
      obtain ⟨b₀, rfl, rfl⟩ :
          ∃ b₀ : Bool, x' = (if b₀ then b else a) ∧ y' = (if b₀ then a else b) := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩]
      let νN : VN → M := fun r ↦ match r.down with
        | 0 => a | 1 => b | m + 2 => if hm : m < k then uM ⟨m, hm⟩ else a
      let φ : FN →[L] M := FreeAlgebra.lift hSatN νN; have hid := congrArg φ (hstep t b₀ i)
      have hφ_w : ∀ d : Bool, φ (wStep t d) = fM (if d then b else a) := fun d ↦ by
        dsimp only [wStep]; rw [FreeAlgebra.lift_quotMk, Term.realize_relabel, htu]
        exact congrArg t.realize (funext fun x ↦ by
          cases x with
          | inl _ => cases d <;> rfl
          | inr j => simp only [Function.comp_apply, Sum.elim_inr, νN, j.isLt, dite_true])
      have hR : φ (wStep t (!b₀)) = fM (if b₀ then a else b) := by
        have hd := hφ_w (!b₀); cases b₀ <;> exact hd
      rwa [← HomClass.realize_term_fin4 φ, ← HomClass.realize_term_fin4 φ,
        FreeAlgebra.lift_iot, FreeAlgebra.lift_iot, hφ_w b₀, hR] at hid
    have hrt := Congruence.principal_iff_reflTransGen_malcevStep.mp hcd; clear hcd
    induction hrt with
    | refl => exact hReq_refl c
    | tail _ hst ih => exact hReq_trans ih (hReq_step hst)
  · let φ : FN →[L] M := FreeAlgebra.lift hSatN fun r ↦
      match r.down with | 0 => a | 1 => b | 2 => c | _ => d
    exact (sup_le (Congruence.principal_le_iff.mpr (Congruence.self_principal a b))
      (((principalDiffCandidate_le_ker_iff φ (g 2) (g 3) (g 0) (g 1)).mpr heq).trans
        (Congruence.ker_le_comap φ (Congruence.principal a b))) :
      Congruence.principal (L := L) (g 0) (g 1) ⊔ θ₀ ≤ (Congruence.principal a b).comap φ) hrev

/-- Equivalence of uniform `HasEDPC` and pointwise `HasPointwiseEDPC` on an equational variety. -/
theorem IsEquationalVariety.hasEDPC_iff_hasPointwiseEDPC [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    HasEDPC V ↔ HasPointwiseEDPC V := by
  rw [isEquationalVariety_iff_eq_classHSP.mp hV]; exact hasEDPC_classHSP_iff_hasPointwiseEDPC V
end UniformPointwiseEquivalence
/-! ### Principal Difference Formula, Köhler–Pigozzi Theorem, and Blok–Pigozzi Theorem -/

section KohlerBlokPigozzi
variable {L : Language.{u, v}}
private lemma iSup_principal_realize_le_iff {M : Type w} [L.Structure M]
    {n : ℕ} {p q : Fin n → L.Term (Fin 4)} {a b c d : M} {χ : L.Congruence M}
    (hQ : DefinesPrincipalCongruencesOn L χ.Quotient p q) :
    (⨆ i : Fin n, Congruence.principal (L := L)
        ((p i).realize ![a, b, c, d]) ((q i).realize ![a, b, c, d])) ≤ χ ↔
      Congruence.principal (L := L) c d ≤ Congruence.principal a b ⊔ χ := by
  have hcomap : (Congruence.principal a b ⊔ χ) c d ↔
      ((Congruence.principal a b).map χ.quotMk).comap χ.quotMk c d := by
    rw [Congruence.comap_map_of_surjective χ.quotMk_surjective, χ.ker_quotMk]
  rw [Congruence.principal_le_iff, hcomap, Congruence.comap_rel, Congruence.map_principal,
    definesPrincipalCongruencesOn_iff.mp hQ, iSup_le_iff]; exact forall_congr' fun i ↦ by
    rw [Congruence.principal_le_iff, ← χ.quotMk_eq_iff,
      HomClass.realize_term_fin4 χ.quotMk, HomClass.realize_term_fin4 χ.quotMk]

private lemma isDuallyBrouwerian_compactCongruence_of_quotients {M : Type w} [L.Structure M] {n : ℕ}
    {p q : Fin n → L.Term (Fin 4)}
    (hquot : ∀ χ : L.Congruence M, DefinesPrincipalCongruencesOn L χ.Quotient p q) :
    IsDuallyBrouwerian (CompactCongruence L M) where
  exists_dualDiff θ ψ := by
    have hsingle : ∀ (α : CompactCongruence L M) (a b : M), ∃ δ : CompactCongruence L M,
        ∀ χ : L.Congruence M,
          (δ : L.Congruence M) ≤ χ ↔ (α : L.Congruence M) ≤ Congruence.principal a b ⊔ χ := by
      intro α a b; obtain ⟨k, c, d, rfl⟩ := CompactCongruence.exists_fin_eq_sup_principal α
      refine ⟨Finset.univ.sup fun j : Fin k ↦ principalDiffCandidate p q (c j) (d j) a b,
        fun χ ↦ ?_⟩; rw [CompactCongruence.coe_finsetUniv_sup_eq_iSup,
        CompactCongruence.coe_finsetUniv_sup_eq_iSup, iSup_le_iff, iSup_le_iff]
      exact forall_congr' fun j ↦ by
        rw [coe_principalDiffCandidate, CompactCongruence.coe_principal,
          iSup_principal_realize_le_iff (hquot χ)]
    obtain ⟨r, u, v, rfl⟩ := CompactCongruence.exists_fin_eq_sup_principal ψ
    have hind : ∀ (m : ℕ) (α : CompactCongruence L M) (x y : Fin m → M),
        ∃ δ : CompactCongruence L M, ∀ χ : L.Congruence M, (δ : L.Congruence M) ≤ χ ↔
          (α : L.Congruence M) ≤
            ((Finset.univ.sup fun j : Fin m ↦ CompactCongruence.principal (x j) (y j) :
              CompactCongruence L M) : L.Congruence M) ⊔ χ := by
      intro m; induction m with
      | zero => exact fun α _ _ ↦ ⟨α, fun _ ↦ by simp⟩
      | succ m ih =>
        intro α x y; obtain ⟨δ₀, hδ₀⟩ := hsingle α (x 0) (y 0)
        obtain ⟨δ, hδ⟩ := ih δ₀ (fun j ↦ x j.succ) (fun j ↦ y j.succ); refine ⟨δ, fun χ ↦ ?_⟩
        rw [hδ χ, hδ₀, ← sup_assoc, Fin.univ_succ, Finset.sup_cons, Finset.sup_map,
          CompactCongruence.coe_sup, CompactCongruence.coe_principal]; rfl
    obtain ⟨δ, hδ⟩ := hind r θ u v; refine ⟨δ, fun ξ ↦ ?_⟩
    rw [← CompactCongruence.coe_le_coe, hδ ξ, ← CompactCongruence.coe_sup,
      CompactCongruence.coe_le_coe]

private lemma coe_dualDiff_principal_of_quotients {M : Type w} [L.Structure M]
    [IsDuallyBrouwerian (CompactCongruence L M)] {n : ℕ} {p q : Fin n → L.Term (Fin 4)}
    (hquot : ∀ χ : L.Congruence M, DefinesPrincipalCongruencesOn L χ.Quotient p q) (a b c d : M) :
    ((dualDiff (CompactCongruence.principal c d) (CompactCongruence.principal a b) :
        CompactCongruence L M) : L.Congruence M) = ⨆ i : Fin n, Congruence.principal (L := L)
        ((p i).realize ![a, b, c, d]) ((q i).realize ![a, b, c, d]) := by
  have heq : principalDiffCandidate p q c d a b =
      dualDiff (CompactCongruence.principal c d) (CompactCongruence.principal a b) := by
    rw [eq_dualDiff_iff]; intro ξ; rw [← CompactCongruence.coe_le_coe, coe_principalDiffCandidate,
      iSup_principal_realize_le_iff (hquot ξ), ← CompactCongruence.coe_principal,
      ← CompactCongruence.coe_principal, ← CompactCongruence.coe_sup, CompactCongruence.coe_le_coe]
  rw [← heq, coe_principalDiffCandidate]

/-- If `classHSP K` has `HasEDPC`, then every `M ∈ classHSP K` has dually Brouwerian
`CompactCongruence L M`. -/
theorem HasEDPC.isDuallyBrouwerian_of_mem_classHSP
    {K : Set (Bundled.{w} L.Structure)} (h : HasEDPC (classHSP K))
    {M : Bundled.{w} L.Structure} (hM : M ∈ classHSP K) :
    IsDuallyBrouwerian (CompactCongruence L M) := let ⟨_, _, _, _, hpq⟩ := h
  isDuallyBrouwerian_compactCongruence_of_quotients fun χ ↦
    hpq (Bundled.of (c := L.Structure) χ.Quotient) (quotient_mem_classHSP hM χ)

/-- On an equational variety `V`, `DefinesPrincipalCongruences V p q` makes `CompactCongruence L M`
dually Brouwerian for every `M ∈ V`. -/
theorem IsEquationalVariety.isDuallyBrouwerian_of_definesPrincipalCongruences
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) {n : ℕ}
    {p q : Fin n → L.Term (Fin 4)} (hpq : DefinesPrincipalCongruences V p q)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) : IsDuallyBrouwerian (CompactCongruence L M) :=
  isDuallyBrouwerian_compactCongruence_of_quotients fun χ ↦
    hpq (Bundled.of (c := L.Structure) χ.Quotient) (hV.quotient_mem hM χ)

/-- On an equational variety `V` with `HasEDPC V`, `CompactCongruence L M` is dually Brouwerian for
every `M ∈ V`. -/
theorem IsEquationalVariety.isDuallyBrouwerian_of_hasEDPC
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (h : HasEDPC V)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) : IsDuallyBrouwerian (CompactCongruence L M) :=
  let ⟨_, _, _, _, hpq⟩ := h
  hV.isDuallyBrouwerian_of_definesPrincipalCongruences hpq hM

/-- **Explicit Principal Difference Formula on Equational Varieties**. -/
theorem IsEquationalVariety.coe_dualDiff_principal {V : Set (Bundled.{w} L.Structure)}
    (hV : IsEquationalVariety V) {n : ℕ} {p q : Fin n → L.Term (Fin 4)}
    (hpq : DefinesPrincipalCongruences V p q) {M : Bundled.{w} L.Structure} (hM : M ∈ V)
    [IsDuallyBrouwerian (CompactCongruence L M)] (a b c d : M) :
    ((dualDiff (CompactCongruence.principal c d) (CompactCongruence.principal a b) :
        CompactCongruence L M) : L.Congruence M) =
      ⨆ i : Fin n, Congruence.principal (L := L)
        ((p i).realize ![a, b, c, d]) ((q i).realize ![a, b, c, d]) :=
  coe_dualDiff_principal_of_quotients (fun χ ↦ hpq (Bundled.of (c := L.Structure) χ.Quotient)
    (hV.quotient_mem hM χ)) a b c d

/-- **Homomorphism Compatibility of Principal Differences on Varieties**: on any equational variety
`V` with `HasEDPC V`, every `f : A →[L] B` (`A, B ∈ V`) preserves `dualDiff` on principal compact
congruences. -/
theorem IsEquationalVariety.map_dualDiff_principal {V : Set (Bundled.{w} L.Structure)}
    (hV : IsEquationalVariety V) (h : HasEDPC V) {A B : Bundled.{w} L.Structure}
    (hA : A ∈ V) (hB : B ∈ V) [IsDuallyBrouwerian (CompactCongruence L A)]
    [IsDuallyBrouwerian (CompactCongruence L B)] (f : A →[L] B) (a b c d : A) :
    CompactCongruence.map f
        (dualDiff (CompactCongruence.principal c d) (CompactCongruence.principal a b)) =
      dualDiff (CompactCongruence.principal (f c) (f d))
        (CompactCongruence.principal (f a) (f b)) := by
  obtain ⟨_, _, _, _, hpq⟩ := h; apply CompactCongruence.ext
  rw [CompactCongruence.coe_map, hV.coe_dualDiff_principal hpq hA a b c d,
    hV.coe_dualDiff_principal hpq hB (f a) (f b) (f c) (f d), Congruence.map_iSup]
  exact iSup_congr fun i ↦ by
    rw [Congruence.map_principal, HomClass.realize_term_fin4 f, HomClass.realize_term_fin4 f]

/-- **Subalgebra Monotonicity of Principal Differences on Equational Varieties**. -/
theorem IsEquationalVariety.coe_dualDiff_principal_le_restrict {V : Set (Bundled.{w} L.Structure)}
    (hV : IsEquationalVariety V) (h : HasEDPC V) {B : Bundled.{w} L.Structure} (hB : B ∈ V)
    (S : L.Substructure B) [IsDuallyBrouwerian (CompactCongruence L S)]
    [IsDuallyBrouwerian (CompactCongruence L B)] (x y s t : S) :
    ((dualDiff (CompactCongruence.principal s t) (CompactCongruence.principal x y) :
        CompactCongruence L S) : L.Congruence S) ≤
      ((dualDiff (CompactCongruence.principal (s : B) (t : B))
          (CompactCongruence.principal (x : B) (y : B)) :
          CompactCongruence L B) : L.Congruence B).restrict S := by
  let BS : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) S
  have hS : BS ∈ V := hV.substructure_mem hB S
  have : IsDuallyBrouwerian (CompactCongruence L BS) :=
    ‹IsDuallyBrouwerian (CompactCongruence L S)›
  rw [Congruence.restrict_def, ← Congruence.map_le_iff, ← CompactCongruence.coe_map,
    hV.map_dualDiff_principal h hS hB S.subtype.toHom x y s t]; exact le_rfl

private lemma exists_ulift_nat_bound_of_term (t : L.Term (ULift.{max u w} ℕ)) :
    ∃ N : ℕ, ∀ {M : Type*} [L.Structure M] {ν₁ ν₂ : ULift.{max u w} ℕ → M},
      (∀ r : ℕ, r < N → ν₁ (ULift.up r) = ν₂ (ULift.up r)) → t.realize ν₁ = t.realize ν₂ := by
  induction t with
  | var x => exact ⟨x.down + 1, fun h ↦ h x.down (Nat.lt_succ_self x.down)⟩
  | func f _ ih =>
    choose bnd hbnd using ih; classical
    refine ⟨Finset.univ.sup bnd, fun h ↦ ?_⟩
    rw [Term.realize_func, Term.realize_func]
    exact congrArg (Structure.funMap f) (funext fun j ↦ hbnd j fun r hr ↦
      h r (lt_of_lt_of_le hr (Finset.le_sup (Finset.mem_univ j))))

private lemma exists_finset_substructure_principal {M : Type w} [L.Structure M] {a b c d : M}
    (hcd : Congruence.principal (L := L) a b c d) :
    ∃ F : Finset M, ∀ (S : L.Substructure M) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S),
      (↑F : Set M) ⊆ S → Congruence.principal (L := L) (⟨a, ha⟩ : S) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ := by
  classical
  have hrt := Congruence.principal_iff_reflTransGen_malcevStep.mp hcd; clear hcd
  induction hrt with
  | refl =>
    exact ⟨∅, fun S ha hb hc _ _ ↦ (Congruence.principal (⟨a, ha⟩ : S) ⟨b, hb⟩).refl ⟨c, hc⟩⟩
  | @tail x y _ hstep ih =>
    obtain ⟨F₁, hF₁⟩ := ih; rcases hstep with ⟨g, x', y', hg, hxy, hgx, hgy⟩
    obtain ⟨R₂, t, u₂, htu⟩ := isUnaryPolyOp_iff_exists_term.mp hg
    refine ⟨insert x (F₁ ∪ Finset.univ.image u₂), fun S ha hb hc hd hsub ↦ ?_⟩
    have hxS : x ∈ S := hsub (Finset.mem_insert_self _ _)
    have hF₁S : (↑F₁ : Set M) ⊆ S := fun w hw ↦
      hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))
    let u₂S : Fin R₂ → S := fun j ↦ ⟨u₂ j, hsub (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem u₂ (Finset.mem_univ j))))⟩
    let gS : S → S := fun z ↦ t.realize (Sum.elim (fun _ ↦ z) u₂S)
    have hgS_poly : IsUnaryPolyOp L gS :=
      isUnaryPolyOp_iff_exists_term.mpr ⟨R₂, t, u₂S, fun _ ↦ rfl⟩
    have hgS_coe : ∀ z : S, (gS z : M) = g z.val := fun z ↦ by
      rw [htu z.val]; change S.subtype (t.realize (Sum.elim (fun _ ↦ z) u₂S)) = _
      rw [← HomClass.realize_term S.subtype]
      exact congrArg t.realize (funext fun w ↦ by cases w <;> rfl)
    obtain ⟨b₀, rfl, rfl⟩ :
        ∃ b₀ : Bool, x' = (if b₀ then b else a) ∧ y' = (if b₀ then a else b) := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩]
    let srcS : S := if b₀ then ⟨b, hb⟩ else ⟨a, ha⟩; let dstS : S := if b₀ then ⟨a, ha⟩ else ⟨b, hb⟩
    have hsrc : Congruence.principal (L := L) (⟨a, ha⟩ : S) ⟨b, hb⟩ srcS dstS := by
      cases b₀; exacts [Congruence.self_principal _ _,
        (Congruence.principal _ _).symm (Congruence.self_principal _ _)]
    have hstepS := hgS_poly.congr_congruence (Congruence.principal _ _) hsrc
    rw [show gS srcS = ⟨x, hxS⟩ from
        Subtype.ext ((hgS_coe srcS).trans (by cases b₀ <;> exact hgx.symm)),
      show gS dstS = ⟨y, hd⟩ from
        Subtype.ext ((hgS_coe dstS).trans (by cases b₀ <;> exact hgy.symm))] at hstepS
    exact (Congruence.principal _ _).trans (hF₁ S ha hb hc hxS hF₁S) hstepS

/-- **Köhler–Pigozzi Free-Algebra Equivalence**: over an algebraic language `L`, `classHSP K` has
`HasEDPC` iff `CompactCongruence L (FreeAlgebra K (ULift.{max u w} ℕ))` is dually Brouwerian. -/
theorem hasEDPC_classHSP_iff_isDuallyBrouwerian_freeAlgebra [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) : HasEDPC (classHSP K) ↔
      IsDuallyBrouwerian (CompactCongruence L (FreeAlgebra K (ULift.{max u w} ℕ))) := by
  refine ⟨fun h ↦ h.isDuallyBrouwerian_of_mem_classHSP
    (freeAlgebra_mem_classHSP K (ULift.{max u w} ℕ)), fun hdb ↦ ?_⟩
  classical
  let VN : Type (max u w) := ULift.{max u w} ℕ; let FN := FreeAlgebra K VN
  let gN : ℕ → FN := fun r ↦ FreeAlgebra.iot K VN (ULift.up r)
  let δN : CompactCongruence L FN :=
    dualDiff (CompactCongruence.principal (gN 2) (gN 3)) (CompactCongruence.principal (gN 0) (gN 1))
  obtain ⟨k, rF, sF, hδN_eq⟩ := CompactCongruence.exists_fin_eq_sup_principal δN
  choose pN hpN using fun i : Fin k ↦ FreeAlgebra.quotMk_surjective K VN (rF i)
  choose qN hqN using fun i : Fin k ↦ FreeAlgebra.quotMk_surjective K VN (sF i)
  let collapse4 : VN → Fin 4 := fun r ↦ if hr : r.down < 4 then ⟨r.down, hr⟩ else 0
  let p (i : Fin k) := (pN i).relabel collapse4; let q (i : Fin k) := (qN i).relabel collapse4
  choose bndP hbndP using fun i : Fin k ↦ exists_ulift_nat_bound_of_term (pN i)
  choose bndQ hbndQ using fun i : Fin k ↦ exists_ulift_nat_bound_of_term (qN i)
  let N₀ : ℕ := max 4 (max (Finset.univ.sup bndP) (Finset.univ.sup bndQ))
  have hN₀_ge4 : 4 ≤ N₀ := le_max_left _ _
  refine hasEDPC_iff_exists.mpr ⟨k, p, q, fun M hM ↦ definesPrincipalCongruencesOn_iff.mpr ?_⟩
  have hSatN : ∀ ⦃t₁ t₂ : L.Term VN⦄, equationalCongruence K VN t₁ t₂ → SatisfiesEquation M t₁ t₂ :=
    fun _ _ ht ↦ satisfiesEquation_of_mem_classHSP hM ht; intro a b c d
  let νBase : VN → M := fun r ↦ (![a, b, c, d] : Fin 4 → M) (collapse4 r)
  have hp_base (i : Fin k) : (p i).realize ![a, b, c, d] = (pN i).realize νBase := by
    rw [Term.realize_relabel]; rfl
  have hq_base (i : Fin k) : (q i).realize ![a, b, c, d] = (qN i).realize νBase := by
    rw [Term.realize_relabel]; rfl
  refine ⟨fun hcd i ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨F, hF_cg⟩ := exists_finset_substructure_principal hcd
    let eF : Fin F.card ≃ F := F.equivFin.symm
    let νExt : VN → M := fun r ↦ if r.down < N₀ then νBase r
      else if hr : r.down - N₀ < F.card then (eF ⟨r.down - N₀, hr⟩).val else a
    let φ : FN →[L] M := FreeAlgebra.lift hSatN νExt; let S : L.Substructure M := φ.range
    let φS : FN →[L] S := ⟨fun x ↦ ⟨φ x, x, rfl⟩, fun f xs ↦ Subtype.ext (φ.map_fun f xs),
      fun {_} r _ _ ↦ isEmptyElim r⟩
    have hφS_surj : Function.Surjective φS := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
    have : IsDuallyBrouwerian (CompactCongruence L S) :=
      CompactCongruence.isDuallyBrouwerian_of_surjective hφS_surj
    have hν4 : ∀ j : Fin 4, νExt (ULift.up j.val) = (![a, b, c, d] : Fin 4 → M) j := fun j ↦ by
      have hjN : j.val < N₀ := lt_of_lt_of_le j.isLt hN₀_ge4
      simp [νExt, hjN, νBase, collapse4, j.isLt]
    have haS : a ∈ S := ⟨gN 0, hν4 0⟩; have hbS : b ∈ S := ⟨gN 1, hν4 1⟩
    have hcS : c ∈ S := ⟨gN 2, hν4 2⟩; have hdS : d ∈ S := ⟨gN 3, hν4 3⟩
    have hFS : (↑F : Set M) ⊆ S := fun w hw ↦ by
      let j : Fin F.card := eF.symm ⟨w, hw⟩; refine ⟨gN (N₀ + j.val), ?_⟩
      change νExt (ULift.up (N₀ + j.val)) = w; have hnot : ¬ N₀ + j.val < N₀ := by omega
      have hsub : N₀ + j.val - N₀ = j.val := by omega
      simp only [νExt, hnot, ↓reduceIte, hsub, j.isLt, ↓reduceDIte]
      exact congrArg Subtype.val (eF.apply_symm_apply ⟨w, hw⟩)
    have hmap_δN : CompactCongruence.map φS δN = ⊥ := by
      rw [CompactCongruence.map_dualDiff_of_surjective hφS_surj, CompactCongruence.map_principal,
        CompactCongruence.map_principal, show φS (gN 0) = ⟨a, haS⟩ from Subtype.ext (hν4 0),
        show φS (gN 1) = ⟨b, hbS⟩ from Subtype.ext (hν4 1),
        show φS (gN 2) = ⟨c, hcS⟩ from Subtype.ext (hν4 2),
        show φS (gN 3) = ⟨d, hdS⟩ from Subtype.ext (hν4 3),
        dualDiff_eq_bot_iff, CompactCongruence.principal_le_iff]; exact hF_cg S haS hbS hcS hdS hFS
    have hi_le :
        CompactCongruence.principal (φS (rF i)) (φS (sF i)) ≤ CompactCongruence.map φS δN := by
      rw [← CompactCongruence.map_principal]; refine CompactCongruence.map_mono φS ?_
      rw [hδN_eq]; exact Finset.le_sup
        (f := fun j : Fin k ↦ CompactCongruence.principal (rF j) (sF j)) (Finset.mem_univ i)
    rw [hmap_δN, le_bot_iff, ← CompactCongruence.coe_eq_bot_iff,
      CompactCongruence.coe_principal] at hi_le
    have hself := Congruence.self_principal (L := L) (φS (rF i)) (φS (sF i))
    rw [hi_le, Congruence.bot_rel] at hself
    have hφ_eq : φ (rF i) = φ (sF i) := congrArg Subtype.val hself
    rw [← hpN i, ← hqN i, FreeAlgebra.lift_quotMk, FreeAlgebra.lift_quotMk] at hφ_eq
    have hp_agree : (pN i).realize νExt = (pN i).realize νBase := hbndP i fun r hr ↦ by
      have hrN : r < N₀ := lt_of_lt_of_le hr
        ((Finset.le_sup (Finset.mem_univ i)).trans ((le_max_left _ _).trans (le_max_right _ _)))
      simp [νExt, hrN]
    have hq_agree : (qN i).realize νExt = (qN i).realize νBase := hbndQ i fun r hr ↦ by
      have hrN : r < N₀ := lt_of_lt_of_le hr
        ((Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _)))
      simp [νExt, hrN]
    rw [hp_base i, hq_base i, ← hp_agree, ← hq_agree]; exact hφ_eq
  · let φ : FN →[L] M := FreeAlgebra.lift hSatN νBase
    have hunit : ((CompactCongruence.principal (gN 2) (gN 3) : CompactCongruence L FN) :
        L.Congruence FN) ≤
        ((CompactCongruence.principal (gN 0) (gN 1) : CompactCongruence L FN) : L.Congruence FN) ⊔
          (δN : L.Congruence FN) := by
      rw [← CompactCongruence.coe_sup, CompactCongruence.coe_le_coe]; exact le_sup_dualDiff _ _
    have hδN_ker : (δN : L.Congruence FN) ≤ Congruence.ker φ := by
      rw [hδN_eq, CompactCongruence.coe_finsetUniv_sup_eq_iSup]; exact iSup_le fun i ↦ by
        rw [CompactCongruence.coe_principal, Congruence.principal_le_iff, Congruence.ker_rel,
          ← hpN i, ← hqN i, FreeAlgebra.lift_quotMk, FreeAlgebra.lift_quotMk,
          ← hp_base i, ← hq_base i]; exact heq i
    have hcomap_le : ((CompactCongruence.principal (gN 0) (gN 1) : CompactCongruence L FN) :
        L.Congruence FN) ⊔ (δN : L.Congruence FN) ≤ (Congruence.principal a b).comap φ :=
      sup_le (Congruence.principal_le_iff.mpr (Congruence.self_principal a b))
        (hδN_ker.trans (Congruence.ker_le_comap φ (Congruence.principal a b)))
    exact (hunit.trans hcomap_le) (Congruence.self_principal (gN 2) (gN 3))

/-- **Köhler–Pigozzi Variety Equivalence**: over an algebraic language `L`, `classHSP K` has
`HasEDPC` iff `CompactCongruence L M` is dually Brouwerian for every `M ∈ classHSP K`. -/
theorem hasEDPC_classHSP_iff_forall_isDuallyBrouwerian [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) :
    HasEDPC (classHSP K) ↔ ∀ M ∈ classHSP K, IsDuallyBrouwerian (CompactCongruence L M) :=
  ⟨fun h _ hM ↦ h.isDuallyBrouwerian_of_mem_classHSP hM,
   fun h ↦ (hasEDPC_classHSP_iff_isDuallyBrouwerian_freeAlgebra K).mpr
     (h _ (freeAlgebra_mem_classHSP K (ULift.{max u w} ℕ)))⟩

/-- Free-algebra Köhler–Pigozzi characterization for an equational variety `V`. -/
theorem IsEquationalVariety.hasEDPC_iff_isDuallyBrouwerian_freeAlgebra [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    HasEDPC V ↔ IsDuallyBrouwerian (CompactCongruence L (FreeAlgebra V (ULift.{max u w} ℕ))) := by
  conv_lhs => rw [isEquationalVariety_iff_eq_classHSP.mp hV]
  exact hasEDPC_classHSP_iff_isDuallyBrouwerian_freeAlgebra V

/-- **Köhler–Pigozzi Characterization for Equational Varieties**: over an algebraic language `L`,
`HasEDPC V` holds iff `CompactCongruence L M` is dually Brouwerian for every `M ∈ V`. -/
theorem IsEquationalVariety.hasEDPC_iff_forall_isDuallyBrouwerian [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    HasEDPC V ↔ ∀ M ∈ V, IsDuallyBrouwerian (CompactCongruence L M) := by
  rw [isEquationalVariety_iff_eq_classHSP.mp hV]
  exact hasEDPC_classHSP_iff_forall_isDuallyBrouwerian V

/-- Four-way `List.TFAE` equivalence for `HasEDPC` on an equational variety `V` over an algebraic
language `L`. -/
theorem IsEquationalVariety.hasEDPC_tfae [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    List.TFAE [HasEDPC V, HasPointwiseEDPC V, ∀ M ∈ V, IsDuallyBrouwerian (CompactCongruence L M),
      IsDuallyBrouwerian (CompactCongruence L (FreeAlgebra V (ULift.{max u w} ℕ)))] := by
  tfae_have 1 ↔ 2 := hV.hasEDPC_iff_hasPointwiseEDPC
  tfae_have 1 ↔ 3 := hV.hasEDPC_iff_forall_isDuallyBrouwerian
  tfae_have 1 ↔ 4 := hV.hasEDPC_iff_isDuallyBrouwerian_freeAlgebra; tfae_finish

/-- **Blok–Pigozzi Variety Congruence-Distributivity Theorem (`classHSP` form)**: if `classHSP K`
has `HasEDPC`, then every `M ∈ classHSP K` satisfies `IsDistribLattice (L.Congruence M)`. -/
theorem HasEDPC.isDistribLattice_congruence_of_mem_classHSP {K : Set (Bundled.{w} L.Structure)}
    (h : HasEDPC (classHSP K)) {M : Bundled.{w} L.Structure} (hM : M ∈ classHSP K) :
    IsDistribLattice (L.Congruence M) :=
  let _ := h.isDuallyBrouwerian_of_mem_classHSP hM
  CompactCongruence.isDistribLattice_congruence_of_isDuallyBrouwerian

/-- **Blok–Pigozzi Variety Congruence-Distributivity Theorem**: on any equational variety `V` with
`HasEDPC V`, every `M ∈ V` satisfies `IsDistribLattice (L.Congruence M)`. -/
theorem IsEquationalVariety.isDistribLattice_congruence_of_hasEDPC
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (h : HasEDPC V)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) : IsDistribLattice (L.Congruence M) :=
  let _ := hV.isDuallyBrouwerian_of_hasEDPC h hM
  CompactCongruence.isDistribLattice_congruence_of_isDuallyBrouwerian
end KohlerBlokPigozzi
/-! ### Boolean Ring vs. Exclusive-Or Separation Witnesses -/

section SeparationWitnesses
/-- Local `CompatibleRing` instance equipping `ZMod 2` with its canonical
`Language.ring`-structure inside the separation witnesses section. -/
@[instance_reducible] local instance instCompatibleRingZMod2EDPC : Ring.CompatibleRing (ZMod 2) :=
  Ring.compatibleRingOfRing (ZMod 2)

/-- Left-hand `4`-ary `Language.ring`-term `(x₀ + x₁) * (x₂ + x₃)` for Boolean rings. -/
def boolRingEDPCLHS : Fin 1 → Language.ring.Term (Fin 4) :=
  fun _ ↦ (Term.var 0 + Term.var 1) * (Term.var 2 + Term.var 3)

/-- Definitional unfolding of `boolRingEDPCLHS`. -/
theorem boolRingEDPCLHS_def :
    boolRingEDPCLHS = fun _ ↦ (Term.var 0 + Term.var 1) * (Term.var 2 + Term.var 3) := rfl

/-- Pointwise evaluation of `boolRingEDPCLHS` at `i : Fin 1`. -/
@[simp, grind =] theorem boolRingEDPCLHS_apply (i : Fin 1) :
    boolRingEDPCLHS i = (Term.var 0 + Term.var 1) * (Term.var 2 + Term.var 3) := rfl

/-- Right-hand `4`-ary `Language.ring`-term `x₂ + x₃` for Boolean rings. -/
def boolRingEDPCRHS : Fin 1 → Language.ring.Term (Fin 4) := fun _ ↦ Term.var 2 + Term.var 3

/-- Definitional unfolding of `boolRingEDPCRHS`. -/
theorem boolRingEDPCRHS_def : boolRingEDPCRHS = fun _ ↦ Term.var 2 + Term.var 3 := rfl

/-- Pointwise evaluation of `boolRingEDPCRHS` at `i : Fin 1`. -/
@[simp, grind =] theorem boolRingEDPCRHS_apply (i : Fin 1) :
    boolRingEDPCRHS i = Term.var 2 + Term.var 3 := rfl

private lemma classHSP_zmod2_subset_commRingClass :
    classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)} ⊆ commRingClass.{0} := by
  conv_rhs => rw [isEquationalVariety_iff_eq_classHSP.mp isEquationalVariety_commRingClass.{0}]
  exact classHSP_mono (Set.singleton_subset_iff.mpr
    (mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing (ZMod 2)), rfl⟩))

private lemma zmod2_eq_transfer {m : ℕ} {t₁ t₂ : Language.ring.Term (Fin m)}
    (hz : ∀ v : Fin m → ZMod 2, t₁.realize v = t₂.realize v)
    {M : Bundled.{0} Language.ring.Structure}
    (hM : M ∈ classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) (v : Fin m → M) :
    t₁.realize v = t₂.realize v := satisfiesEquation_iff.mp (satisfiesEquation_of_mem_classHSP hM
    (equationalCongruence_rel.mpr fun A hA ↦ by
      rw [Set.mem_singleton_iff] at hA; subst hA; exact satisfiesEquation_iff.mpr hz)) v

private lemma definesPrincipalCongruencesOn_of_bool_commRing (R : Type) [CommRing R]
    [Ring.CompatibleRing R] (hchar : ∀ x : R, x + x = 0) (hidem : ∀ x : R, x * x = x) :
    DefinesPrincipalCongruencesOn Language.ring R boolRingEDPCLHS boolRingEDPCRHS := by
  rw [definesPrincipalCongruencesOn_iff]; have hneg : ∀ x : R, -x = x := fun x ↦ by
    calc -x = -x + (x + x) := by rw [hchar x, add_zero]
      _ = x := by rw [← add_assoc, neg_add_cancel, zero_add]
  have hadd_eq_sub : ∀ x y : R, x + y = x - y := fun x y ↦ by rw [sub_eq_add_neg, hneg]
  intro a b c d; let e : R := a + b; let θe : Language.ring.Congruence R :=
    { toSetoid := ⟨fun u v ↦ e * (u + v) = u + v,
        ⟨fun u ↦ by rw [hchar u, mul_zero], fun {u v} h ↦ by rwa [add_comm v u],
          fun {u v x} h₁ h₂ ↦ by
            have hux : u + x = (u + v) + (v + x) := by
              rw [hadd_eq_sub u x, hadd_eq_sub u v, hadd_eq_sub v x, sub_add_sub_cancel]
            rw [hux, mul_add, h₁, h₂]⟩⟩
      fun_equiv' := fun {_} f {xs ys} hxy ↦ by cases f with
        | add => simp only [Ring.CompatibleRing.funMap_add]
                 rw [add_add_add_comm (xs 0) (xs 1) (ys 0) (ys 1), mul_add, hxy 0, hxy 1]
        | mul => simp only [Ring.CompatibleRing.funMap_mul]
                 have hdecomp : xs 0 * xs 1 + ys 0 * ys 1 =
                     (xs 0 + ys 0) * xs 1 + ys 0 * (xs 1 + ys 1) := by
                   rw [hadd_eq_sub (xs 0 * xs 1), hadd_eq_sub (xs 0) (ys 0),
                     hadd_eq_sub (xs 1) (ys 1), sub_mul, mul_sub, sub_add_sub_cancel]
                 rw [hdecomp, mul_add, ← mul_assoc, mul_left_comm e (ys 0) (xs 1 + ys 1),
                   hxy 0, hxy 1]
        | neg => simp only [Ring.CompatibleRing.funMap_neg, hneg]; exact hxy 0
        | zero => simp only [Ring.CompatibleRing.funMap_zero, hchar 0, mul_zero]
        | one => simp only [Ring.CompatibleRing.funMap_one, hchar 1, mul_zero] }
  have heval : (∀ i : Fin 1, (boolRingEDPCLHS i).realize ![a, b, c, d] =
        (boolRingEDPCRHS i).realize ![a, b, c, d]) ↔ e * (c + d) = c + d :=
    ⟨fun h ↦ by simpa [boolRingEDPCLHS_apply, boolRingEDPCRHS_apply, e] using h 0,
     fun h _ ↦ by simpa [boolRingEDPCLHS_apply, boolRingEDPCRHS_apply, e] using h⟩
  rw [heval]; refine ⟨fun hcd ↦
    (Congruence.principal_le_iff.mpr (hidem e) : Congruence.principal a b ≤ θe) hcd, fun hcd ↦ ?_⟩
  let poly : R → R := fun z ↦ (z + b) * (c + d) + d
  have hpoly : IsUnaryPolyOp Language.ring poly := isUnaryPolyOp_iff_exists_term.mpr
    ⟨3, (Term.var (Sum.inl ()) + Term.var (Sum.inr 0)) * Term.var (Sum.inr 1) +
      Term.var (Sum.inr 2), ![b, c + d, d], fun z ↦ by simp [poly]⟩
  have hpa : poly a = c := by dsimp [poly]; rw [hcd, add_assoc, hchar d, add_zero]
  have hpb : poly b = d := by dsimp [poly]; rw [hchar b, zero_mul, zero_add]
  rw [← hpa, ← hpb]
  exact hpoly.congr_congruence (Congruence.principal a b) (Congruence.self_principal a b)

/-- **Boolean Ring Principal Congruence Theorem**: over `Language.ring`, the single `4`-ary equation
`(x₀ + x₁) * (x₂ + x₃) ≈ x₂ + x₃` defines principal congruences across `classHSP {ZMod 2}`. -/
theorem definesPrincipalCongruences_classHSP_zmod2 : DefinesPrincipalCongruences
    (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)})
    boolRingEDPCLHS boolRingEDPCRHS := by
  rintro ⟨R, str⟩ hM
  obtain ⟨instCR, hstr⟩ := mem_commRingClass_iff.mp (classHSP_zmod2_subset_commRingClass hM)
  change CommRing R at instCR; change (@Ring.compatibleRingOfRing R
    instCR.toAdd instCR.toMul instCR.toNeg instCR.toOne instCR.toZero).toStructure = str at hstr
  have hchar_term : ∀ x : R,
      @Term.realize Language.ring R str (Fin 1) ![x] (Term.var 0 + Term.var 0) =
        @Term.realize Language.ring R str (Fin 1) ![x] 0 :=
    fun x ↦ zmod2_eq_transfer (m := 1) (t₁ := Term.var 0 + Term.var 0) (t₂ := 0)
      (fun v ↦ by simpa using (by decide : ∀ z : ZMod 2, z + z = 0) (v 0)) hM ![x]
  have hidem_term : ∀ x : R,
      @Term.realize Language.ring R str (Fin 1) ![x] (Term.var 0 * Term.var 0) =
        @Term.realize Language.ring R str (Fin 1) ![x] (Term.var 0) :=
    fun x ↦ zmod2_eq_transfer (m := 1) (t₁ := Term.var 0 * Term.var 0) (t₂ := Term.var 0)
      (fun v ↦ by simpa using (by decide : ∀ z : ZMod 2, z * z = z) (v 0)) hM ![x]
  subst hstr; let _ : CommRing R := instCR; let _ : Ring.CompatibleRing R :=
    @Ring.compatibleRingOfRing R instCR.toAdd instCR.toMul instCR.toNeg instCR.toOne instCR.toZero
  exact definesPrincipalCongruencesOn_of_bool_commRing R
    (fun x ↦ by simpa using hchar_term x) (fun x ↦ by simpa using hidem_term x)

/-- Over `Language.ring`, `(boolRingEDPCLHS, boolRingEDPCRHS)` defines principal congruences on
`ZMod 2`. -/
theorem definesPrincipalCongruencesOn_zmod2 :
    DefinesPrincipalCongruencesOn Language.ring (ZMod 2) boolRingEDPCLHS boolRingEDPCRHS :=
  definesPrincipalCongruences_classHSP_zmod2 (Bundled.of (c := Language.ring.Structure) (ZMod 2))
    (subset_classHSP _ (Set.mem_singleton _))

/-- Positive witness: `classHSP {ZMod 2}` over `Language.ring` satisfies `HasEDPC`. -/
theorem hasEDPC_classHSP_zmod2 :
    HasEDPC (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) :=
  ⟨1, Nat.one_pos, boolRingEDPCLHS, boolRingEDPCRHS, definesPrincipalCongruences_classHSP_zmod2⟩

/-- Positive witness: `classHSP {ZMod 2}` over `Language.ring` satisfies `HasPointwiseEDPC`. -/
theorem hasPointwiseEDPC_classHSP_zmod2 :
    HasPointwiseEDPC (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)}) :=
  hasEDPC_classHSP_zmod2.hasPointwiseEDPC

/-- Negative witness: `x₂ ≈ x₂` does not define principal congruences on `ZMod 2`. -/
theorem not_definesPrincipalCongruencesOn_zmod2_var2 :
    ¬ DefinesPrincipalCongruencesOn Language.ring (ZMod 2)
      (fun _ : Fin 1 ↦ (Term.var 2 : Language.ring.Term (Fin 4)))
      (fun _ : Fin 1 ↦ (Term.var 2 : Language.ring.Term (Fin 4))) := by
  intro h; have h01 : (0 : ZMod 2) = 1 := h.eq_of_realize_diag_left (a := 0) fun _ ↦ rfl
  revert h01; decide

/-- Negative witness: `x₂ ≈ x₂` does not define principal congruences across `classHSP {ZMod 2}`. -/
theorem not_definesPrincipalCongruences_classHSP_zmod2_var2 :
    ¬ DefinesPrincipalCongruences (classHSP {Bundled.of (c := Language.ring.Structure) (ZMod 2)})
      (fun _ : Fin 1 ↦ (Term.var 2 : Language.ring.Term (Fin 4)))
      (fun _ : Fin 1 ↦ (Term.var 2 : Language.ring.Term (Fin 4))) :=
  fun h ↦ not_definesPrincipalCongruencesOn_zmod2_var2
    (h (Bundled.of (c := Language.ring.Structure) (ZMod 2))
      (subset_classHSP _ (Set.mem_singleton _)))

/-- By the Blok–Pigozzi Structure Theorem, `binLanguage.CompactCongruence (BoolXor × BoolXor)` is
not dually Brouwerian. -/
theorem not_isDuallyBrouwerian_compactCongruence_boolXor_prod :
    ¬ IsDuallyBrouwerian (CompactCongruence binLanguage (BoolXor × BoolXor)) := fun _ ↦
  not_isCongruenceDistributive_boolXor_prod <|
    isCongruenceDistributive_iff.mpr
      CompactCongruence.isDistribLattice_congruence_of_isDuallyBrouwerian

/-- Negative witness: `classHSP {BoolXor}` over `binLanguage` does not satisfy `HasEDPC`. -/
theorem not_hasEDPC_classHSP_boolXor :
    ¬ HasEDPC (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) := by
  intro hedpc
  have hmem := subset_classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}
    (Set.mem_singleton _)
  exact not_isCongruenceDistributive_boolXor_prod <|
    isCongruenceDistributive_iff.mpr
      (hedpc.isDistribLattice_congruence_of_mem_classHSP (prod_mem_classHSP hmem hmem))

/-- Negative witness: `classHSP {BoolXor}` over `binLanguage` does not satisfy
`HasPointwiseEDPC`. -/
theorem not_hasPointwiseEDPC_classHSP_boolXor :
    ¬ HasPointwiseEDPC (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) := by
  rw [← hasEDPC_classHSP_iff_hasPointwiseEDPC]; exact not_hasEDPC_classHSP_boolXor
end SeparationWitnesses
end FirstOrder.Language
